"""Exercise the Scala encoder on synthetic inputs without the licensed suite."""

from __future__ import annotations

import pytest

from pocketbench import adapter, records
from pocketbench.encoder_rules import RULE_F, RULE_MASK_PADDING, first_violation
from tests.conftest import built_adapter
from tests.encoder_vectors import raw_config

F = 8
FLAGS = {"none": 0x00, "r": 0x10, "f": 0x40, "f+r": 0x50}


def _vector(flags: list[int], f: int = F) -> bytes:
    stride = (f + 7) // 8
    return raw_config(f, ((fl, bytes(stride)) for fl in flags))


def _init_phase_cases():
    for r in (0, 1, 3, 7):
        for t in sorted({0, r, r + 1}):
            for name, bits in FLAGS.items():
                flags = [0x50 | r] * t + [bits | r] + [r]
                yield pytest.param(flags, id=f"R={r}-t={t}-{name}")


CASES = [
    *_init_phase_cases(),
    pytest.param([0x50, 0x00, 0x08], id="R>7-after-init"),
    pytest.param([0x5f], id="R=15-at-t=0"),
    pytest.param([0x50, 0x53, 0x13], id="R-rises-mid-stream-f-cleared"),
    pytest.param([0x50, 0x53, 0x53, 0x03], id="R-rises-mid-stream-valid"),
]


@pytest.mark.parametrize("flags", CASES)
def test_the_spec_stops_where_encoder_rules_finds_the_first_broken_rule(flags, tmp_path):
    _check(_vector(flags), tmp_path)


@pytest.mark.parametrize("f", [0, 65536])
def test_the_spec_refuses_f_where_encoder_rules_does(f, tmp_path):
    _check(_vector([0x50], f=f), tmp_path)


@pytest.mark.parametrize("f,field", [
    (1, b"\x80"), (5, b"\xf8"), (8, b"\xff"), (13, b"\xff\xf8"),
])
def test_zero_padding_keeps_all_data_bits(f, field, tmp_path):
    data = raw_config(f, [(0x50, field)], mask=field)
    assert first_violation(data) is None
    _check(data, tmp_path)
    decoded = adapter.run_verb(built_adapter("pocketplus-scala"), "decompress",
                               tmp_path / "out.rec", tmp_path / "decoded.rec")
    assert decoded.completed, decoded.reason
    assert decoded.output == records.Container(f, (records.Record(records.STATUS_DECODED, f, field),))


@pytest.mark.parametrize("f,bad", [
    (1, b"\xc0"), (5, b"\xf9"), (7, b"\xff"), (13, b"\xff\xfc"),
])
def test_nonzero_padding_stops_at_the_first_field(f, bad, tmp_path):
    data = raw_config(f, [(0x50, bad)])
    assert _check(data, tmp_path).records == ()


def test_nonzero_padding_in_the_initial_mask_stops_before_the_first_packet(tmp_path):
    data = raw_config(13, [(0x50, b"\xff\xf8")], mask=b"\xff\xf9")
    assert _check(data, tmp_path).records == ()


def test_nonzero_padding_preserves_only_the_valid_prefix(tmp_path):
    # Decoder.witnessPacket in the Scala specification gives the first 13 bits independently.
    data = raw_config(1, [(0x50, b"\x00"), (0, b"\x01"), (0, b"\x80")])
    out = _check(data, tmp_path)
    assert out.records == (records.Record(0, 13, b"\x81\xa0"),)


def _check(data: bytes, tmp_path) -> records.Container:
    d = built_adapter("pocketplus-scala")
    inp = tmp_path / "in.rec"
    container = records.from_raw_config(data)
    inp.write_bytes(records.encode(container))
    run = adapter.run_verb(d, "compress", inp, tmp_path / "out.rec")
    assert run.returncode == 0 and run.summary is not None and run.output is not None, run.reason

    v = first_violation(data)
    # Record 0 is the initial mask. Packet t is record t + 1.
    stop = None
    if v is not None:
        stop = 0 if v.rule in (RULE_F, RULE_MASK_PADDING) else v.t + 1
    assert run.summary["stopped_at"] == stop, (v, run.summary)
    assert (run.summary["error"] is None) == (v is None)
    expected_count = v.t if v else len(container.records) - 1
    assert run.summary["records_out"] == len(run.output.records) == expected_count
    return run.output
