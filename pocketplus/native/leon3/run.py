#!/usr/bin/env python3
"""Runs the generated C on a simulated LEON3 (SPARC V8) and reports how many cycles a packet takes.

bench.c is built for each size of vectors, with the cross compiler for the simulator and with the C compiler of
the host. This script fails when:
 - the program stops early, or its decoder does not give back the input vectors;
 - the packets are not the ones of the host;
 - a packet takes more than TOLERANCE longer than in baseline.json. `--update` writes that file again.

With --reference, it also times the reference C of https://github.com/tanagraspace/ccsds124 on the same input
vectors, to compare, and fails when the packets differ. The times of the reference have no limit.

The cycles come from SIS (install-sis.sh): its instruction timings for the LEON3, with an instruction and a data
cache of 4 KiB each, direct mapped, and 17 cycles for a miss. They are repeatable, but they are estimates: a board
has its own caches and memory. They are for a few inputs, and do not bound the worst case.

Needs sparc64-linux-gnu-gcc (package gcc-sparc64-linux-gnu of Debian and Ubuntu), cc and SIS.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
NATIVE = HERE.parent
GENERATED = NATIVE / "generated"
BUILD = NATIVE / "build" / "leon3"
BASELINE = HERE / "baseline.json"

SIZES = [720, 8192, 65535]  # F: 720 is the size of the reference test vectors, 65535 the largest one
TOLERANCE = 0.05
TIMEOUT = 300  # seconds, for one program

CROSS = "sparc64-linux-gnu-"
TARGET = ["-m32", "-mcpu=leon3", "-msoft-float", "-O2", "-ffreestanding", "-fno-pic", "-fno-pie",
          "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-nostdinc", f"-I{HERE / 'include'}"]
LINK = ["-m32", "-nostdlib", "-static", "-no-pie", "-Wl,--build-id=none", "-T", HERE / "leon3.ld"]

CASE = re.compile(
    r"^CASE f=(\d+) changed=(\d+) packet=(\w+) bits=(\d+) encode=(\d+) decode=(\d+) digest=(\d+)$", re.M)

Key = tuple[int, int, str]  # F, percentage of the bits that change, kind of packet


@dataclass(frozen=True)
class Case:
    """A CASE line of bench.c."""

    bits: int
    encode: int
    decode: int
    digest: int


@dataclass(frozen=True)
class Codec:
    name: str
    sources: list[Path]
    flags: list[str]  # with {f} for the size of the vectors


def generated_c() -> Codec:
    # GenC drops the parentheses around `a || (b && c)`, see build.sh
    return Codec("pocketplus", [HERE / "codec_pocketplus.c", GENERATED / "pocketplus.c"],
                 ["-Wall", "-Wextra", "-Wno-parentheses", f"-I{GENERATED}"])


def reference_c(folder: Path) -> Codec:
    """`folder` is implementations/c of the repository of the reference."""
    codec = [p for p in sorted((folder / "src").glob("*.c")) if p.name != "cli.c"]
    if not codec:
        raise RuntimeError(f"no reference C in {folder}")
    return Codec("reference", [HERE / "codec_reference.c", *codec],
                 [f"-I{folder / 'include'}", "-DCCSDS124_MAX_PACKET_LENGTH={f}U"])


def command(*args: object) -> str:
    done = subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=TIMEOUT,
                          stdin=subprocess.DEVNULL)
    if done.returncode != 0:
        raise RuntimeError(f"{' '.join(map(str, args))}\n{done.stdout}{done.stderr}")
    return done.stdout


def cases(output: str, where: str) -> dict[Key, Case]:
    found = {(int(f), int(p), kind): Case(*map(int, numbers)) for f, p, kind, *numbers in CASE.findall(output)}
    if "\nDONE" not in output or not found:
        raise RuntimeError(f"{where} did not finish:\n{output[-2000:]}")
    return found


def measure(codec: Codec, f: int, sis: Path) -> tuple[dict[Key, Case], int]:
    """The cases on the LEON3, and the size of the code of the codec in bytes."""
    build = BUILD / f"{codec.name}-{f}"
    build.mkdir(parents=True, exist_ok=True)
    flags = ["-std=c11", *(x.format(f=f) for x in codec.flags), f"-DPP_BENCH_F={f}"]
    builtin = command(f"{CROSS}gcc", "-print-file-name=include").strip()

    def compile_for_leon3(source: Path, *extra: str) -> Path:
        out = build / f"{source.stem}.o"
        command(f"{CROSS}gcc", *TARGET, "-isystem", builtin, *extra, "-c", source, "-o", out)
        return out

    objects = [compile_for_leon3(p, *flags) for p in codec.sources]
    bench = [compile_for_leon3(HERE / "bench.c", *flags), compile_for_leon3(HERE / "crt0.S"),
             # Not to turn the loop of memset into a call of memset
             compile_for_leon3(HERE / "platform.c", "-std=gnu11", "-fno-tree-loop-distribute-patterns")]
    command(f"{CROSS}gcc", *LINK, *bench, *objects, "-o", build / "leon3.elf")
    command(os.environ.get("CC", "cc"), "-O2", *flags, HERE / "bench.c", HERE / "platform_host.c", *codec.sources,
            "-o", build / "host")

    expected = cases(command(build / "host"), f"{codec.name} on the host, F = {f},")
    got = cases(command(sis, "-leon3", "-nfp", "-dumbio", "-r", build / "leon3.elf"),
                f"{codec.name} on the LEON3, F = {f},")
    check_same_packets(got, expected, f"{codec.name}: the packets of the LEON3 are not the ones of the host")
    sizes = command(f"{CROSS}size", *objects[1:]).splitlines()[1:]  # without codec_*.c
    return got, sum(int(line.split()[0]) for line in sizes)


def check_same_packets(a: dict[Key, Case], b: dict[Key, Case], message: str) -> None:
    if {k: (c.bits, c.digest) for k, c in a.items()} != {k: (c.bits, c.digest) for k, c in b.items()}:
        raise RuntimeError(message)


def name_of(key: Key) -> str:
    return "{}/{}%/{}".format(*key)


def table(op: str, ours: dict[Key, Case], reference: dict[Key, Case], baseline: dict[str, dict[str, int]],
          mhz: float) -> list[str]:
    head = ["F", "Bits that change", "Packet", "Cycles", "per bit", "ms", "Baseline"]
    if reference:
        head += ["Reference C: cycles", "ms", "Ratio"]
    lines = [f"#### {op.capitalize()}", "", f"| {' | '.join(head)} |",
             f"| ---: | ---: | --- {'| ---: ' * (len(head) - 3)}|"]
    for key, case in ours.items():
        cycles = getattr(case, op)
        before = baseline.get(name_of(key), {}).get(op)
        row = [str(key[0]), f"{key[1]}%", key[2], f"{cycles:,}", f"{cycles / key[0]:.0f}", f"{cycles / mhz / 1000:.1f}",
               f"{cycles / before - 1:+.1%}" if before else "new"]
        if reference:
            other = getattr(reference[key], op)
            row += [f"{other:,}", f"{other / mhz / 1000:.1f}", f"{cycles / other:.1f}×"]
        lines.append(f"| {' | '.join(row)} |")
    return [*lines, ""]


def compare(ours: dict[Key, Case], baseline: dict[str, dict[str, int]]) -> tuple[list[str], bool]:
    """The reasons to fail, and whether a time is much better than in the baseline."""
    failures, faster = [], False
    for key, case in ours.items():
        for op in ("encode", "decode"):
            cycles, before = getattr(case, op), baseline.get(name_of(key), {}).get(op)
            if not before:
                failures.append(f"{name_of(key)}: no {op} time in {BASELINE.name}")
            elif cycles > before * (1 + TOLERANCE):
                failures.append(f"{name_of(key)}: {op} takes {cycles:,} cycles, "
                                f"{cycles / before - 1:+.1%} against {before:,}")
            elif cycles < before * (1 - TOLERANCE):
                faster = True
    return failures, faster


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--sis", type=Path, default=NATIVE / "build" / "sis" / "sis", help="the simulator")
    parser.add_argument("--reference", type=Path, metavar="DIR", help="implementations/c of the reference repository")
    parser.add_argument("--mhz", type=float, default=50, help="clock for the times in ms (default: the 50 MHz of SIS)")
    parser.add_argument("--summary", type=Path, help="also append the report to this file")
    parser.add_argument("--update", action="store_true", help="write baseline.json from this run")
    args = parser.parse_args()

    try:
        codecs = [generated_c()] + ([reference_c(args.reference)] if args.reference else [])
        with ThreadPoolExecutor() as pool:
            runs = [[pool.submit(measure, codec, f, args.sis) for f in SIZES] for codec in codecs]
            results = [{k: c for run in of_codec for k, c in run.result()[0].items()} for of_codec in runs]
            code = [of_codec[0].result()[1] for of_codec in runs]
        ours, reference = results[0], results[1] if args.reference else {}
        if reference:
            check_same_packets(ours, reference, "The packets are not the ones of the reference C")
    except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
        print(f"FAILED: {error}", file=sys.stderr)
        return 1

    if args.update:
        entries = [f'  "{name_of(k)}": {{"encode": {c.encode}, "decode": {c.decode}}}' for k, c in ours.items()]
        BASELINE.write_text("{\n" + ",\n".join(entries) + "\n}\n")
    baseline = json.loads(BASELINE.read_text()) if BASELINE.exists() else {}
    failures, faster = compare(ours, baseline)

    lines = [f"### Generated C on a simulated LEON3, {args.mhz:g} MHz", ""]
    if failures:
        lines += ["**Failed:**", "", *(f"- {x}" for x in failures), ""]
    if faster:
        lines += [f"Some times are more than {TOLERANCE:.0%} better than the baseline: run `run.py --update` to keep "
                  "the gain.", ""]
    for op in ("encode", "decode"):
        lines += table(op, ours, reference, baseline, args.mhz)
    lines += [f"Size of the code: {code[0]:,} bytes" + (f", reference C {code[1]:,}." if reference else "."), "",
              "R_t = 7. An `update` packet has neither the mask nor the input vector, a `full` one has both. Each time "
              "is the longest of a few packets, not a bound of the worst case. The simulator (SIS) has the instruction "
              "timings of the LEON3 and two caches of 4 KiB: these are estimates."]
    text = "\n".join(lines) + "\n"
    print(text)
    if args.summary:
        with args.summary.open("a") as out:
            out.write(text)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
