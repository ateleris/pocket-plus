"""Tests for conformance: mock-driven runs against expected-output files.

Conformance reports, it does not grade: a run carries counts, the names of the vectors that
failed and why, and never a pass/fail verdict. Every implementation runs every phase.
"""

from pathlib import Path

from pocketbench import adapter, conformance
from pocketbench.adapter.discovery import discover_adapters
from pocketbench.orchestrate import Prepared
from tests.conftest import scripted_adapter
from tests.encoder_vectors import raw_config

REPO = Path(__file__).resolve().parents[1]


def _mock_prepared() -> Prepared:
    found = discover_adapters(REPO / "adapters", repo_root=REPO, variables={})
    (mock,) = [d for d in found if d.manifest.name == "mock"]
    return Prepared(adapter=mock, capabilities=adapter.capabilities(mock))


# 0x50 (f and r) at t = 0 satisfies the init phase for R = 0, so a default vector breaks no input rule.
def _raw_config(fields: list[bytes], flags: list[int] | None = None, f: int = 16) -> bytes:
    flags = flags or [0x50] + [0] * (len(fields) - 1)
    return raw_config(f, zip(flags, fields))


def _vector(data_dir: Path, phase: str, stem: str, payload: bytes) -> None:
    sub, suffix = {"encoder": ("encoder_input", ".raw+config"),
                   "decoder": ("decoder_input", ".124+config")}[phase]
    (data_dir / sub).mkdir(parents=True, exist_ok=True)
    (data_dir / sub / f"{stem}{suffix}").write_bytes(payload)


def _expected(data_dir: Path, outputs: dict[str, bytes]) -> None:
    for rel, data in outputs.items():
        path = data_dir / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def test_run_counts_a_matching_vector_as_passed(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "encoder", "encoder_sequence_0000", _raw_config([b"HE", b"LL"]))
    _expected(data_dir, {"encoder_output/encoder_sequence_0000.124": b"HELL"})
    result = conformance.run(_mock_prepared(), data_dir=data_dir,
                             mode="encoder", results_file=tmp_path / "log.txt")
    assert (result.total, result.passed, result.failed) == (1, 1, 0)
    assert result.failures == [] and result.reasons == {}


def test_run_reports_failing_vectors_and_why(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "encoder", "encoder_sequence_0000", _raw_config([b"HE"]))
    _vector(data_dir, "encoder", "encoder_sequence_0001", _raw_config([b"AB", b"CD"], [0x50, 0x80]))
    _vector(data_dir, "encoder", "encoder_sequence_0002", _raw_config([b"HE"]))
    _vector(data_dir, "encoder", "encoder_sequence_0003", _raw_config([b"HE"]))
    _expected(data_dir, {
        "encoder_output/encoder_sequence_0000.124": b"HE",
        "encoder_output/encoder_sequence_0001.124": b"ABCD",
        "encoder_output/encoder_sequence_0002.124": b"XX",
    })
    log = tmp_path / "log.txt"
    result = conformance.run(_mock_prepared(), data_dir=data_dir,
                             mode="encoder", results_file=log)

    assert (result.total, result.passed, result.failed) == (4, 1, 3)
    assert result.failures == [
        "encoder_sequence_0001.124", "encoder_sequence_0002.124", "encoder_sequence_0003.124",
    ]
    assert result.reasons == {
        "encoder_sequence_0001.124": "stopped: codec error 7",
        "encoder_sequence_0002.124": "mismatch",
        "encoder_sequence_0003.124": "no expected output",
    }
    assert result.encoder_categories == {
        "encoder_sequence_0001.124": "stopped too early",
        "encoder_sequence_0002.124": "output mismatch",
        "encoder_sequence_0003.124": "missing reference",
    }
    assert not hasattr(result, "ok") and not hasattr(result, "strict")

    body = log.read_text()
    assert "1 passed, 3 failed of 4" in body
    assert "encoder_sequence_0001.124  stopped: codec error 7" in body


def test_every_phase_runs_without_an_opt_in(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "decoder", "decoder_sequence_00000",
            b"\x00" + (16).to_bytes(4, "big") + b"\xaa\xbb")
    # The mock cannot start with F unknown, so it reports the one element as failed.
    _expected(data_dir, {"decoder_output/decoder_sequence_00000.raw+large_f": b"\x01" + bytes(4)})
    result = conformance.run(_mock_prepared(), data_dir=data_dir, mode="decoder")
    assert (result.total, result.passed) == (1, 1)


def test_run_honors_limit(tmp_path):
    data_dir = tmp_path / "data"
    for i in range(3):
        _vector(data_dir, "encoder", f"encoder_sequence_000{i}", _raw_config([b"HE"]))
    result = conformance.run(_mock_prepared(), data_dir=data_dir, mode="encoder", limit=2)
    assert result.total == 2 and result.failed == 2


def test_a_crashing_codec_is_one_failed_vector_and_the_sweep_continues(tmp_path):
    data_dir = tmp_path / "data"
    for i in range(2):
        _vector(data_dir, "encoder", f"encoder_sequence_000{i}", _raw_config([b"HE"]))
    p = Prepared(adapter=scripted_adapter(tmp_path, "os.kill(os.getpid(), 9)"),
                 capabilities=adapter.Capabilities())
    _expected(data_dir, {f"encoder_output/encoder_sequence_000{i}.124": b"HE" for i in range(2)})
    result = conformance.run(p, data_dir=data_dir, mode="encoder")
    assert (result.total, result.failed) == (2, 2)
    assert set(result.reasons.values()) == {"crashed: signal 9"}


def _mixed_suite(data_dir: Path) -> None:
    """Vectors that pass, stop, mismatch and lack an expected output, in that order of names."""
    cases = [([b"HE"], None, b"HE"), ([b"AB", b"CD"], [0x50, 0x80], b"ABCD"),
             ([b"HE"], None, b"XX"), ([b"HE"], None, None)] * 3
    for i, (fields, flags, expected) in enumerate(cases):
        _vector(data_dir, "encoder", f"encoder_sequence_{i:04d}", _raw_config(fields, flags))
        if expected is not None:
            _expected(data_dir, {f"encoder_output/encoder_sequence_{i:04d}.124": expected})


def test_a_parallel_sweep_reports_exactly_what_a_serial_one_does(tmp_path):
    data_dir = tmp_path / "data"
    _mixed_suite(data_dir)
    serial = conformance.run(_mock_prepared(), data_dir=data_dir, mode="encoder",
                             results_file=tmp_path / "serial.txt", jobs=1)
    parallel = conformance.run(_mock_prepared(), data_dir=data_dir,
                               mode="encoder", results_file=tmp_path / "parallel.txt", jobs=4)
    assert (parallel.total, parallel.passed, parallel.failed) == (serial.total, serial.passed, serial.failed) == (12, 3, 9)
    assert parallel.failures == serial.failures
    assert parallel.reasons == serial.reasons
    assert parallel.encoder_categories == serial.encoder_categories
    assert (tmp_path / "parallel.txt").read_text() == (tmp_path / "serial.txt").read_text()


def test_a_crash_in_a_parallel_sweep_is_still_one_failed_vector(tmp_path):
    data_dir = tmp_path / "data"
    for i in range(6):
        _vector(data_dir, "encoder", f"encoder_sequence_000{i}", _raw_config([b"HE"]))
    p = Prepared(adapter=scripted_adapter(tmp_path, "os.kill(os.getpid(), 9)"),
                 capabilities=adapter.Capabilities())
    _expected(data_dir, {f"encoder_output/encoder_sequence_000{i}.124": b"HE" for i in range(6)})
    result = conformance.run(p, data_dir=data_dir, mode="encoder", jobs=3)
    assert (result.total, result.failed) == (6, 6)
    assert set(result.reasons.values()) == {"crashed: signal 9"}


def test_a_failure_names_the_input_rule_and_whether_the_codec_encoded_past_it(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "encoder", "encoder_sequence_0000", _raw_config([b"HE", b"LL"], [0x50, 0x08]))
    _vector(data_dir, "encoder", "encoder_sequence_0001", _raw_config([b"HE"], [0x00]))
    _vector(data_dir, "encoder", "encoder_sequence_0002", _raw_config([b"HE"]))
    _expected(data_dir, {
        "encoder_output/encoder_sequence_0000.124": b"HE",
        "encoder_output/encoder_sequence_0001.124": b"XX",
        "encoder_output/encoder_sequence_0002.124": b"XX",
    })
    log = tmp_path / "log.txt"
    result = conformance.run(_mock_prepared(), data_dir=data_dir,
                             mode="encoder", results_file=log)

    assert result.reasons == {
        "encoder_sequence_0000.124": "mismatch; input invalid at t=1 (R > 7), codec encoded past it",
        "encoder_sequence_0001.124":
            "mismatch; input invalid at t=0 (init phase flags (3.3.2)), codec encoded past it",
        "encoder_sequence_0002.124": "mismatch",
    }
    assert result.rules == {
        "encoder_sequence_0000.124": "R > 7",
        "encoder_sequence_0001.124": "init phase flags (3.3.2)",
        "encoder_sequence_0002.124": "no input rule",
    }
    assert result.by_rule()[-1] == ("no input rule", 1)
    assert ("# encoder failures by input rule: 1 R > 7, 1 init phase flags (3.3.2), "
            "1 no input rule") in log.read_text()


def test_a_codec_stopping_before_the_invalid_packet_is_told_apart(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "encoder", "encoder_sequence_0000",
            _raw_config([b"AB", b"CD", b"EF"], [0x50, 0x80, 0x08]))
    _expected(data_dir, {"encoder_output/encoder_sequence_0000.124": b"ABCD"})
    result = conformance.run(_mock_prepared(), data_dir=data_dir, mode="encoder")
    assert result.reasons["encoder_sequence_0000.124"].endswith(
        "; input invalid at t=2 (R > 7), codec stopped at t=1, before it")
    assert result.encoder_categories == {"encoder_sequence_0000.124": "stopped too early"}


def test_correct_stop_with_wrong_prefix_is_an_output_mismatch(tmp_path):
    # The mock rejects the second packet in both cases. Only the prefix differs.
    for name in ("match", "mismatch"):
        _vector(tmp_path, "encoder", name, _raw_config([b"AB", b"CD"], [0x50, 0x88]))
    _expected(tmp_path, {"encoder_output/match.124": b"AB", "encoder_output/mismatch.124": b"XX"})
    result = conformance.run(_mock_prepared(), data_dir=tmp_path, mode="encoder")
    assert result.phases["encoder"].groups == {"R > 7": conformance.Counts(2, 1)}
    assert result.encoder_categories == {"mismatch.124": "output mismatch"}


def test_rule_counts_cover_only_encoder_failures_in_a_both_mode_run(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "encoder", "encoder_sequence_0000", _raw_config([b"HE", b"LL"], [0x50, 0x08]))
    _vector(data_dir, "decoder", "decoder_sequence_00000",
            b"\x00" + (16).to_bytes(4, "big") + b"\xaa\xbb")
    _expected(data_dir, {
        "encoder_output/encoder_sequence_0000.124": b"HE",
        "decoder_output/decoder_sequence_00000.raw+large_f": b"XX",
    })
    result = conformance.run(_mock_prepared(), data_dir=data_dir, mode="both")
    assert result.failed == 2
    assert result.by_rule() == [("R > 7", 1), ("no input rule", 0)]


def test_a_crash_on_an_invalid_input_names_the_rule_without_an_outcome(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "encoder", "encoder_sequence_0000", _raw_config([b"HE"], [0x1f]))
    p = Prepared(adapter=scripted_adapter(tmp_path, "os.kill(os.getpid(), 6)"),
                 capabilities=adapter.Capabilities())
    _expected(data_dir, {"encoder_output/encoder_sequence_0000.124": b""})
    result = conformance.run(p, data_dir=data_dir, mode="encoder")
    assert result.reasons == {
        "encoder_sequence_0000.124": "crashed: signal 6; input invalid at t=0 (R > 7)",
    }
    assert result.encoder_categories == {"encoder_sequence_0000.124": "crash"}


def test_decoder_failures_name_no_input_rule(tmp_path):
    data_dir = tmp_path / "data"
    _vector(data_dir, "decoder", "decoder_sequence_00000",
            b"\x00" + (16).to_bytes(4, "big") + b"\xaa\xbb")
    _expected(data_dir, {"decoder_output/decoder_sequence_00000.raw+large_f": b"XX"})
    log = tmp_path / "log.txt"
    result = conformance.run(_mock_prepared(), data_dir=data_dir, mode="decoder",
                             results_file=log)
    assert result.reasons == {"decoder_sequence_00000.raw+large_f": "mismatch"}
    assert result.rules == {} and result.by_rule() == []
    assert "input rule" not in log.read_text()


def test_phase_counts_and_groups_include_passing_vectors(tmp_path):
    # Two vectors breaking the same rule. The mock stops at the invalid packet only for 'a'.
    for name, flag in (("a", 0x88), ("b", 0x08), ("c", 0x08)):
        _vector(tmp_path, "encoder", name, _raw_config([b"AB", b"CD"], [0x50, flag]))
        _expected(tmp_path, {f"encoder_output/{name}.124": b"AB"})

    received = b"\x00" + (16).to_bytes(4, "big") + b"AB"
    _vector(tmp_path, "decoder", "a", b"\x01" + received)
    _vector(tmp_path, "decoder", "b", received)
    _vector(tmp_path, "decoder", "c", received)
    _expected(tmp_path, {
        "decoder_output/a.raw+large_f": b"\x02\x01" + bytes(4),
        "decoder_output/b.raw+large_f": b"\x00AB" + (16).to_bytes(4, "big"),
    })

    log = tmp_path / "log.txt"
    result = conformance.run(_mock_prepared(), data_dir=tmp_path, mode="both", limit=2,
                             jobs=2, results_file=log)
    assert (result.total, result.passed, result.failed) == (4, 2, 2)
    assert result.phases["encoder"].groups == {"R > 7": conformance.Counts(2, 1)}
    assert result.phases["decoder"].groups == {
        "F = 0, packet loss": conformance.Counts(1, 1),
        "F > 0, no packet loss": conformance.Counts(1, 0),
    }
    assert result.encoder_categories == {"b.124": "encoded past invalid packet"}
    assert result.decoder_categories == {"b.raw+large_f": "F undetermined"}
    assert "b.124  mismatch; input invalid at t=1 (R > 7), codec encoded past it\n" in log.read_text()
    assert "b.raw+large_f  mismatch; F undetermined" in log.read_text()

    full = conformance.run(_mock_prepared(), data_dir=tmp_path, mode="both", limit=0)
    assert full.total == 6
    assert len(full.encoder_categories) == full.phases["encoder"].failed == 2
    assert full.decoder_categories["c.raw+large_f"] == "missing reference"
    assert len(full.decoder_categories) == full.phases["decoder"].failed == 2


def test_a_decoder_that_stops_too_early_keeps_adapter_detail_local(tmp_path):
    from pocketbench.report import conformance_markdown

    _vector(tmp_path, "decoder", "secret", b"\x00" + (13).to_bytes(4, "big") + b"AB")
    _expected(tmp_path, {"decoder_output/secret.raw+large_f": b"\x01" + bytes(4)})
    result = conformance.run(_mock_prepared(), data_dir=tmp_path, mode="decoder")
    assert result.reasons == {"secret.raw+large_f": "stopped: codec error -9"}
    summary = conformance_markdown([result], "decoder")
    assert "| stopped too early | 1 | 100.00% |" in summary
    assert "codec error" not in summary and "secret" not in summary
    assert "Encoder" not in summary and "Overall" not in summary


def test_a_decoder_stop_in_the_right_place_does_not_hide_the_mismatch(tmp_path, monkeypatch):
    from pocketbench.records import STATUS_UNDECODABLE, Container, Record

    _vector(tmp_path, "decoder", "a", b"")
    _expected(tmp_path, {"decoder_output/a.raw+large_f": b"\x00\xaa" + (8).to_bytes(4, "big")})
    run = adapter.VerbRun(0, "", {"stopped_at": 1, "error": "codec error -1"},
                          Container(8, (Record(STATUS_UNDECODABLE, 0, b""),)))
    monkeypatch.setattr(adapter, "run_verb", lambda *args, **kwargs: run)
    result = conformance.run(_mock_prepared(), data_dir=tmp_path, mode="decoder")
    assert result.decoder_categories == {"a.raw+large_f": "rejected decodable packet"}


def test_the_summary_separates_timeouts_crashes_and_nonzero_exits(tmp_path):
    from pocketbench.report import conformance_markdown

    for name, field in (("a", b"AB"), ("b", b"CD"), ("c", b"EF"), ("d", b"GH")):
        _vector(tmp_path, "encoder", name, _raw_config([field], [0x50]))
        _expected(tmp_path, {f"encoder_output/{name}.124": field})
    body = """
source = next(a for a in sys.argv if a.startswith("--in=")).removeprefix("--in=")
data = Path(source).read_bytes()
if b"EF" in data:
    os.kill(os.getpid(), 6)
if b"GH" in data:
    sys.exit(1)
time.sleep(60)
"""
    p = Prepared(adapter=scripted_adapter(tmp_path, body), capabilities=adapter.Capabilities())
    result = conformance.run(p, data_dir=tmp_path, mode="encoder", timeout=3)
    assert result.reasons == {"a.124": "timeout", "b.124": "timeout",
                              "c.124": "crashed: signal 6", "d.124": "exit 1"}
    summary = conformance_markdown([result], "encoder")
    assert "| timeout | 2 | 50.00% |" in summary
    assert "| crash | 1 | 25.00% |" in summary
    assert "| nonzero exit | 1 | 25.00% |" in summary


def test_empty_phase_has_no_rate_or_breakdown(tmp_path):
    from pocketbench.report import conformance_markdown

    result = conformance.run(_mock_prepared(), data_dir=tmp_path, mode="encoder")
    summary = conformance_markdown([result], "encoder")
    assert "| mock | Encoder | 0 | 0 | 0 | — |" in summary
    assert "<details>" not in summary


def test_both_phases_distinguish_execution_errors_from_broken_output(tmp_path, monkeypatch):
    from pocketbench.records import Container

    _vector(tmp_path, "encoder", "a", _raw_config([b"AB"], [0x08]))
    _expected(tmp_path, {"encoder_output/a.124": b"AB"})
    _vector(tmp_path, "decoder", "a", b"")
    _expected(tmp_path, {"decoder_output/a.raw+large_f": (8).to_bytes(4, "big")})
    prepared = _mock_prepared()
    for run, category in [
        (adapter.VerbRun(-9, "", None, None, "truncated"), "crash"),
        (adapter.VerbRun(1, "", None, None, "truncated"), "nonzero exit"),
        (adapter.VerbRun(None, "", None, None), "timeout"),
        (adapter.VerbRun(0, "", {}, None), "execution failure"),
        (adapter.VerbRun(0, "", None, Container(0)), "execution failure"),
        (adapter.VerbRun(0, "", {}, None, "truncated"), "malformed output"),
        (adapter.VerbRun(0, "", {}, Container(None)), "malformed output"),
    ]:
        monkeypatch.setattr(adapter, "run_verb", lambda *args, **kwargs: run)
        result = conformance.run(prepared, data_dir=tmp_path, mode="both")
        assert result.encoder_categories == {"a.124": category}
        assert result.decoder_categories == {"a.raw+large_f": category}
