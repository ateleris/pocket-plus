"""CLI rendering tests over a canned run, so no adapter is built or executed."""

from __future__ import annotations

import re
from pathlib import Path

import pytest
from typer.testing import CliRunner

from pocketbench import cli
from pocketbench.adapter.discovery import discover_adapters
from pocketbench.api import BenchRun, PocketBench, PocketBenchError, SweepRun, ValidationRun
from pocketbench.benchmark import BenchMetrics
from pocketbench.config import Config, Settings
from pocketbench.sweep import SweepResult
from pocketbench.validate import ValidationResult

# Typer forces colored output when GITHUB_ACTIONS / FORCE_COLOR is set, splitting matched text.
_ANSI = re.compile(r"\x1b\[[0-9;]*m")


def _plain(output: str) -> str:
    return _ANSI.sub("", output)


class _Named:
    def __init__(self, name: str):
        self.name = name
        self.manifest = self


class _CannedBench:
    class config:
        select_impls = staticmethod(
            lambda names, command=None: [_Named("impl-a"), _Named("impl-b")]
        )
        select_datasets = staticmethod(lambda names: [_Named(f"set-{i}") for i in range(3)])

    calls: list[dict] = []

    def bench(self, *args, **kwargs):
        self.calls.append(kwargs)
        metrics = [
            BenchMetrics(impl="mock", vector="simple", operation=op, num_packets=10, size_bytes=900,
                         time_ms=1.0, us_per_pkt=1.0, packets_per_sec=1000.0, mb_per_sec=1.0)
            for op in ("compress", "decompress")
        ]
        return BenchRun(metrics=metrics, build_infos=[], environment={}, iterations=1)

    def sweep(self, impls, datasets=None, **kwargs):
        if not impls:
            raise PocketBenchError("sweep needs at least one implementation")
        self.calls.append(kwargs)

        def row(dataset, robustness, output_bits):
            return SweepResult(
                impl="mock", group="corpus", dataset=dataset, pt=10, ft=None, rt=50,
                robustness=robustness, packets=10, packet_bits=8, input_bits=80,
                output_bits=output_bits, ratio=80 / output_bits if output_bits else None,
                reason=None if output_bits else "stopped: codec error 3",
            )

        results = [row("corpus-a", 0, 40), row("corpus-b", 0, 20),
                   row("corpus-a", 1, 80), row("corpus-b", 1, None)]
        return SweepRun(results=results, parameters={}, environment={})

    def validate(self, impls, datasets, **kwargs):
        return ValidationRun(results=[
            ValidationResult("impl-a", "set-1", "round-trip", True),
            ValidationResult("impl-b", "set-1", "round-trip", False, "1 of 2 packets not decoded"),
        ])

    def write_report(self, run):
        if isinstance(run, SweepRun):
            return [Path("sweep.json")]
        return Path("benchmark.md"), Path("benchmark.json")


@pytest.fixture
def bench_output(monkeypatch):
    monkeypatch.setattr(cli, "_load", lambda config: _CannedBench())

    def run(*flags: str) -> str:
        result = CliRunner().invoke(cli.app, ["bench", *flags], env={"COLUMNS": "200"})
        assert result.exit_code == 0, result.output
        return _plain(result.output)

    return run


def test_bench_shows_only_the_overview_by_default(bench_output):
    out = bench_output()
    assert "Throughput Overview (MB/s)" in out
    assert "Compress: simple" not in out


@pytest.mark.parametrize("flag", ["-v", "--verbose"])
def test_bench_verbose_adds_the_per_dataset_tables(bench_output, flag):
    out = bench_output(flag)
    assert "Compress: simple" in out and "Decompress: simple" in out
    assert out.index("Decompress: simple") < out.index("Throughput Overview (MB/s)")


def test_bench_summarizes_the_selection_by_default(bench_output):
    out = bench_output()
    assert "Selection: 2 implementations, 3 datasets" in out
    assert "set-1" not in out


def test_bench_verbose_lists_the_selection(bench_output):
    out = bench_output("-v")
    assert "impl-b" in out and "set-2" in out


@pytest.mark.parametrize("command", ["validate", "profile"])
def test_commands_with_a_selection_take_verbose(command):
    assert "--verbose" in _plain(CliRunner().invoke(cli.app, [command, "--help"]).output)


def test_bench_passes_the_time_budget_through(bench_output):
    _CannedBench.calls.clear()
    bench_output("--time-budget", "1.5")
    bench_output()
    assert [c["time_budget"] for c in _CannedBench.calls] == [1.5, None]


def _sweep(monkeypatch, *flags: str, exit_code: int = 0) -> str:
    monkeypatch.setattr(cli, "_load", lambda config: _CannedBench())
    result = CliRunner().invoke(cli.app, ["sweep", *flags], env={"COLUMNS": "200"})
    assert result.exit_code == exit_code, result.output
    return _plain(result.output)


def test_sweep_passes_value_specs_through(monkeypatch):
    _CannedBench.calls.clear()
    _sweep(monkeypatch, "-i", "mock", "--pt", "1-3", "--ft", "off", "--robustness", "0,7")
    (call,) = _CannedBench.calls
    assert (call["pt"], call["ft"], call["rt"], call["robustness"]) == ([1, 2, 3], [None], None, [0, 7])


def test_sweep_shows_group_means_and_counts_incomplete_runs(monkeypatch):
    out = _sweep(monkeypatch, "-i", "mock")
    assert "corpus" in out and "3.00" in out and "1.00" in out
    assert "corpus-a" not in out
    assert "1 measurement did not complete" in out and "stopped: codec error 3" in out
    assert "sweep.json" in out


def test_sweep_verbose_lists_every_dataset(monkeypatch):
    out = _sweep(monkeypatch, "-i", "mock", "-v")
    assert "corpus-a" in out and "corpus-b" in out


@pytest.mark.parametrize(
    "flags",
    [("-i", "mock", "--pt", "5-1"), ("-i", "mock", "--robustness", "off"), ("--pt", "1")],
)
def test_sweep_usage_errors_exit_2(monkeypatch, flags):
    _sweep(monkeypatch, *flags, exit_code=2)


def test_validate_appends_a_markdown_summary(monkeypatch, tmp_path):
    monkeypatch.setattr(cli, "_load", lambda config: _CannedBench())
    summary = tmp_path / "summary.md"
    summary.write_text("earlier step\n")
    result = CliRunner().invoke(cli.app, ["validate", "--summary", str(summary)])
    assert result.exit_code == 1, result.output
    text = summary.read_text()
    assert text.startswith("earlier step\n### Validation: 1 of 2 checks passed")
    assert "**FAIL** round-trip: 1 of 2 packets not decoded" in text


class _CannedConformance:
    class config:
        class settings:
            results_dir = Path("results")

    def conformance(self, impls, **kwargs):
        from pocketbench import encoder_rules
        from pocketbench.api import ConformanceRun
        from pocketbench.conformance import ConformanceResult, Counts, PhaseResult

        failing = ConformanceResult(
            impl="impl-a", mode="both", total=1200, passed=1197, failed=3,
            failures=["encoder_sequence_00001.124", "encoder_sequence_00002.124",
                      "decoder_sequence_00003.raw+large_f"],
            rules={"encoder_sequence_00001.124": "R > 7",
                   "encoder_sequence_00002.124": encoder_rules.NO_RULE},
            reasons={"encoder_sequence_00001.124": "mismatch; private encoder detail",
                     "decoder_sequence_00003.raw+large_f": "exit 1: private adapter message"},
            encoder_categories={"encoder_sequence_00001.124": "encoded past invalid packet",
                                "encoder_sequence_00002.124": "output mismatch"},
            decoder_categories={"decoder_sequence_00003.raw+large_f": "nonzero exit"},
            phases={
                "encoder": PhaseResult(200, 198, {"R > 7": Counts(4, 3),
                                                  encoder_rules.NO_RULE: Counts(196, 195)}),
                "decoder": PhaseResult(1000, 999, {"F > 0, packet loss": Counts(1000, 999)}),
            },
        )
        clean = ConformanceResult(
            impl="impl-b", mode="both", total=1200, passed=1200,
            phases={
                "encoder": PhaseResult(200, 200, {"no input rule": Counts(200, 200)}),
                "decoder": PhaseResult(1000, 1000, {"F > 0, packet loss": Counts(1000, 1000)}),
            },
        )
        return ConformanceRun(results=[failing, clean], mode="both")


def test_conformance_appends_counts_but_no_vector_names_to_the_summary(monkeypatch, tmp_path):
    monkeypatch.setattr(cli, "_load", lambda config: _CannedConformance())
    summary = tmp_path / "summary.md"
    summary.write_text("earlier step\n")
    result = CliRunner().invoke(
        cli.app, ["conformance", "--mode", "both", "--summary", str(summary)],
        env={"COLUMNS": "120"})
    assert result.exit_code == 0, result.output
    text = summary.read_text()
    assert text.startswith("earlier step\n### Conformance (both)\n")
    assert "| impl-a | Encoder | 200 | 198 | 2 | 99.00% |" in text
    assert "| impl-a | Decoder | 1,000 | 999 | 1 | 99.90% |" in text
    assert "| impl-a | Overall | 1,200 | 1,197 | 3 | 99.75% |" in text
    assert "| impl-b | Overall | 1,200 | 1,200 | 0 | 100.00% |" in text
    assert text.count("<details>") == text.count("</details>") == 4
    assert text.count("| Primary encoder failure | Failed | % of failures |") == 1
    assert text.count("| Primary decoder failure | Failed | % of failures |") == 1
    assert "| encoded past invalid packet | 1 | 50.00% |" in text
    assert "| output mismatch | 1 | 50.00% |" in text
    assert "| R > 7 | 4 | 3 | 1 | 75.00% | 50.00% |" in text
    assert "| nonzero exit | 1 | 100.00% |" in text
    assert "| F > 0, packet loss | 1,000 | 999 | 1 | 99.90% | 100.00% |" in text
    assert "| no input rule | 200 | 200 | 0 | 100.00% | — |" in text
    for output in (text, _plain(result.output)):
        assert "Primary encoder failure" in output and "Primary decoder failure" in output
        assert "encoded past invalid packet" in output and "output mismatch" in output
        assert "nonzero exit" in output and "99.75%" in output
        assert "private" not in output and "sequence_0000" not in output


@pytest.mark.parametrize("command", ["build", "validate"])
def test_a_failed_build_shows_what_it_printed_on_stdout(command, tmp_path, monkeypatch):
    adapter_dir = tmp_path / "adapters" / "failing"
    adapter_dir.mkdir(parents=True)
    printed = "[error] HTTP response code: 429 [/x]"  # sbt prints errors on stdout; not Rich markup
    (adapter_dir / "adapter.toml").write_text(
        f"build = \"sh -c 'echo \\\"{printed}\\\"; exit 1'\"\nentrypoint = \"adapter\"\n"
    )
    config = Config(
        settings=Settings(ccsds124_root=tmp_path, results_dir=tmp_path / "results"), datasets={},
        adapters=discover_adapters(tmp_path / "adapters", repo_root=tmp_path, variables={}),
        conformance_suite=None,
    )
    monkeypatch.setattr(cli, "PocketBench", lambda _, **callbacks: PocketBench(config, **callbacks))
    result = CliRunner().invoke(cli.app, [command, "--impl", "failing"])
    assert result.exit_code == 1
    assert printed in _plain(result.output)
