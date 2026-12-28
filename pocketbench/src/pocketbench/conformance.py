"""UAB/CNES conformance: run each suite vector through an adapter and compare it to the suite's output.

The suite is 7,935 encoder + 16,965 decoder vectors (``.raw+config`` / ``.124+config``), each with
its expected output beside it (``encoder_output/*.124`` / ``decoder_output/*.raw+large_f``). Each
vector is re-framed into the record container (``records.py``, which copies bytes and judges
nothing), run through the same ``compress`` / ``decompress`` verb every other command uses,
converted back to the suite's format and compared byte for byte with that expected output. Every
implementation runs every vector: whatever its codec does with a malformed input is the result.

It reports, it does not grade: counts, the failing vector names and why each failed, and no
verdict, so a failing vector never affects the exit code (only a run that could not execute does).
A failing encoder vector's reason also names the yellow-book input rule it breaks, if any
(``encoder_rules``), and whether the codec encoded past that packet.
"""

from __future__ import annotations

import os
import shutil
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

from pocketbench import adapter, encoder_rules, explain, records
from pocketbench.adapter import VerbRun
from pocketbench.orchestrate import Prepared

# Per phase: (input subdir, input suffix, output subdir, output suffix).
_PHASES = {
    "encoder": ("encoder_input", ".raw+config", "encoder_output", ".124"),
    "decoder": ("decoder_input", ".124+config", "decoder_output", ".raw+large_f"),
}

# Per phase: (re-frame the suite input, convert the output back, the verb that runs it).
_CODEC_PATH = {
    "encoder": (records.from_raw_config, records.to_124, "compress"),
    "decoder": (records.from_124_config, records.to_raw_large_f, "decompress"),
}


@dataclass
class Counts:
    total: int = 0
    passed: int = 0

    @property
    def failed(self) -> int:
        return self.total - self.passed


@dataclass
class PhaseResult(Counts):
    """Each vector belongs to one group, regardless of whether it passed."""

    groups: dict[str, Counts] = field(default_factory=dict)

    def record(self, group: str, passed: bool) -> None:
        for counts in (self, self.groups.setdefault(group, Counts())):
            counts.total += 1
            counts.passed += int(passed)


@dataclass
class ConformanceResult:
    impl: str
    mode: str
    total: int = 0
    passed: int = 0
    failed: int = 0
    # Names of the vectors that failed, sorted.
    failures: list[str] = field(default_factory=list)
    # Why each failing vector failed: mismatch, stopped: <error>, crashed: signal N, timeout, ...
    reasons: dict[str, str] = field(default_factory=dict)
    # The input rule each failing encoder vector breaks, encoder_rules.NO_RULE when it breaks none.
    rules: dict[str, str] = field(default_factory=dict)
    results_file: Path | None = None
    phases: dict[str, PhaseResult] = field(default_factory=dict)
    # One fixed category per failed vector. Raw adapter errors stay in reasons.
    decoder_categories: dict[str, str] = field(default_factory=dict)
    encoder_categories: dict[str, str] = field(default_factory=dict)

    def by_rule(self) -> list[tuple[str, int]]:
        """Encoder failure counts per broken input rule, most frequent first, then those breaking
        none; empty without encoder failures."""
        if not self.rules:
            return []
        counts = Counter(self.rules.values())
        unexplained = counts.pop(encoder_rules.NO_RULE, 0)
        return [*counts.most_common(), (encoder_rules.NO_RULE, unexplained)]


def rule_summary(result: ConformanceResult) -> str:
    """The failures split by input rule, e.g. ``3,896 R > 7, 607 nonzero padding, 0 no input rule``."""
    return ", ".join(f"{n:,} {rule}" for rule, n in result.by_rule())


@dataclass(frozen=True)
class VectorRun:
    """Outcome of running one suite vector through an adapter."""

    run: VerbRun
    data: bytes | None  # the output in the suite's format; None when nothing usable was written
    violation: encoder_rules.Violation | None = None
    packet_loss: bool = False


def run_vector(
    p: Prepared, phase: str, input_file: Path, workdir: Path, timeout: int = 60
) -> VectorRun:
    """Run one vector through the adapter.

    Shared by the sweep (``run``) and by ``explain``, so a single-vector re-run reproduces exactly
    what the sweep did.
    """
    reframe, convert, verb = _CODEC_PATH[phase]
    inp, out = workdir / "vector.rec", workdir / "output.rec"
    raw = input_file.read_bytes()
    container = reframe(raw)
    inp.write_bytes(records.encode(container))
    run = adapter.run_verb(p.adapter, verb, inp, out, timeout=timeout)
    return VectorRun(
        run, convert(run.output) if run.output is not None else None,
        violation=encoder_rules.first_violation(raw) if phase == "encoder" else None,
        packet_loss=phase == "decoder" and any(r.kind & 1 for r in container.records),
    )


def run(
    p: Prepared,
    *,
    data_dir: Path,
    mode: str,
    results_file: Path | None = None,
    limit: int | None = None,
    on_progress: Callable[[str, int, int], None] | None = None,
    timeout: int = 60,
    jobs: int | None = None,
) -> ConformanceResult:
    """Run the selected phase(s) through the adapter and compare each output to the suite's.

    Vectors run ``jobs`` at a time (default: one per CPU), each in its own adapter process and
    working directory, so the result does not depend on ``jobs``.
    """
    if limit is not None and limit < 0:
        raise ValueError("limit must be non-negative (0 = all vectors)")
    phases = ("encoder", "decoder") if mode == "both" else (mode,)
    result = ConformanceResult(impl=p.name, mode=mode, results_file=results_file)
    with tempfile.TemporaryDirectory() as tmp, \
            ThreadPoolExecutor(max_workers=jobs or os.cpu_count() or 1) as pool:
        for phase in phases:
            stats = result.phases[phase] = PhaseResult()
            in_subdir, in_suffix, out_subdir, out_suffix = _PHASES[phase]
            inputs = sorted((data_dir / in_subdir).glob(f"*{in_suffix}"))
            if limit:
                inputs = inputs[:limit]

            def check(input_file: Path, phase=phase, in_suffix=in_suffix, out_suffix=out_suffix,
                      out_subdir=out_subdir) -> tuple[str, VectorResult]:
                out_name = input_file.name[: -len(in_suffix)] + out_suffix
                workdir = Path(tempfile.mkdtemp(dir=tmp))
                try:
                    return out_name, _check_vector(p, phase, input_file, workdir,
                                                   data_dir / out_subdir / out_name, timeout)
                finally:
                    shutil.rmtree(workdir, ignore_errors=True)

            for i, (out_name, outcome) in enumerate(pool.map(check, inputs), 1):
                stats.record(outcome.group, outcome.reason is None)
                if outcome.reason is not None:
                    result.reasons[out_name] = outcome.reason
                    if phase == "encoder":
                        result.rules[out_name] = outcome.group
                        result.encoder_categories[out_name] = outcome.category
                    else:
                        result.decoder_categories[out_name] = outcome.category
                if on_progress and i % 1000 == 0:
                    on_progress(phase, i, len(inputs))
            result.total += stats.total
            result.passed += stats.passed
            result.failed += stats.failed
    result.failures = sorted(result.reasons)
    _write_log(result)
    return result


@dataclass(frozen=True)
class VectorResult:
    group: str  # based on the input and reference alone, independent of the adapter
    reason: str | None = None  # None on a byte-for-byte match
    category: str = ""  # set only on failure


def packets_out(vr: VectorRun) -> int | None:
    """How many records the adapter wrote, None when it wrote no usable output."""
    return len(vr.run.output.records) if vr.run.output is not None else None


def _decoder_group(reference: bytes, packet_loss: bool) -> str:
    f = explain.trailer_f(reference)
    if f is None:
        return "missing F trailer"
    width = "F > 0" if f else "F = 0"
    return f"{width}, " + ("packet loss" if packet_loss else "no packet loss")


def _failure_category(phase: str, vr: VectorRun, reference: bytes) -> str:
    """Pick one category after the byte comparison has failed."""
    if vr.run.returncode is None:
        return "timeout"
    if vr.run.returncode < 0:
        return "crash"
    if vr.run.returncode != 0:
        return "nonzero exit"
    output = vr.run.output
    if vr.run.output_error is not None or (output is not None and output.f is None):
        return "malformed output"
    if output is None or vr.data is None or vr.run.summary is None:
        return "execution failure"
    if phase == "decoder":
        # A stop is not an error by itself: the suite stops at a packet with an invalid length.
        if (vr.run.summary.get("stopped_at") is not None
                and len(output.records) < len(explain.parse_frames(reference).frames)):
            return "stopped too early"
        return explain.decoder_mismatch(reference, vr.data)

    # Rejecting an invalid packet can produce a normal codec stop. Compare the
    # emitted packet count with the expected prefix before interpreting that stop.
    if vr.violation is not None:
        if len(output.records) > vr.violation.t:
            return "encoded past invalid packet"
        if len(output.records) < vr.violation.t:
            return "stopped too early"
    elif vr.run.summary.get("stopped_at") is not None:
        return "stopped too early"
    return "output mismatch"


def _check_vector(
    p: Prepared, phase: str, input_file: Path, workdir: Path,
    expected: Path, timeout: int,
) -> VectorResult:
    """Classify without re-running the adapter or retaining the vector's bytes."""
    if not expected.is_file():
        group = "missing reference"
        if phase == "encoder":
            violation = encoder_rules.first_violation(input_file.read_bytes())
            group = violation.rule if violation else encoder_rules.NO_RULE
        return VectorResult(group, "no expected output", "missing reference")
    vr = run_vector(p, phase, input_file, workdir, timeout)
    reference = expected.read_bytes()
    if phase == "encoder":
        group = vr.violation.rule if vr.violation else encoder_rules.NO_RULE
    else:
        group = _decoder_group(reference, vr.packet_loss)
    if vr.data == reference:
        return VectorResult(group)
    reason = "mismatch" if vr.run.reason == "ok" else vr.run.reason
    if vr.violation:
        did = encoder_rules.outcome(vr.violation, packets_out(vr))
        reason += f"; {vr.violation}" + (f", {did}" if did else "")
    return VectorResult(group, reason, _failure_category(phase, vr, reference))


def _write_log(result: ConformanceResult) -> None:
    """Write the counts plus one failing vector per line with its reason."""
    if result.results_file is None:
        return
    result.results_file.parent.mkdir(parents=True, exist_ok=True)
    lines = [
        f"# Conformance: {result.impl} ({result.mode})",
        f"# {result.passed} passed, {result.failed} failed of {result.total}",
        *(f"# {phase}: {stats.passed} passed, {stats.failed} failed of {stats.total}"
          for phase, stats in result.phases.items()),
        *([f"# encoder failures by input rule: {rule_summary(result)}"] if result.rules else []),
        "",
    ]
    for name in result.failures:
        # Encoder reasons already describe the stop relative to the invalid packet.
        category = result.decoder_categories.get(name)
        lines.append(f"{name}  {result.reasons[name]}" + (f"; {category}" if category else ""))
    result.results_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
