"""reference-c refuses the encoder inputs that the codec's own cross-validation harness refuses."""

from __future__ import annotations

import pytest

from pocketbench import adapter, records
from tests.conftest import built_adapter
from tests.encoder_vectors import raw_config

ZERO, BAD_PADDING = b"\x00\x00", b"\x00\x01"  # 13 bits


@pytest.mark.parametrize("flags,at", [
    ([0x50, 0x08], 2),
    ([0x40], 1),
    ([0x51, 0x41], 2),
    ([0x51, 0x11], 2),
    ([0x50, 0x53, 0x13], 3),
], ids=["R>7", "r-cleared-at-t=0", "r-cleared-at-t=R", "f-cleared-at-t=R", "R-rises-f-cleared"])
def test_invalid_flags_stop_the_encoder(flags, at, tmp_path):
    _assert_stops(raw_config(13, [(flag, ZERO) for flag in flags]), at, tmp_path)


def test_nonzero_padding_stops_the_encoder(tmp_path):
    _assert_stops(raw_config(13, [(0x50, ZERO)], mask=BAD_PADDING), 0, tmp_path)
    _assert_stops(raw_config(13, [(0x50, ZERO), (0x00, BAD_PADDING)]), 2, tmp_path)


def test_the_packets_before_the_first_invalid_one_are_encoded(tmp_path):
    fields = [b"\xff\xf8", ZERO, b"\x00\x08", ZERO]
    run = _compress(raw_config(13, list(zip([0x51, 0x51, 0x01, 0x07], fields)), mask=b"\xff\xf8"), tmp_path)
    assert run.summary["stopped_at"] == 4 and len(run.output.records) == 3  # t = 3 <= R_t = 7


def _assert_stops(raw: bytes, at: int, tmp_path) -> None:
    run = _compress(raw, tmp_path)
    assert run.summary["stopped_at"] == at, run.reason
    assert run.reason == "stopped: codec error -1"
    assert len(run.output.records) == max(at - 1, 0)


def _compress(raw: bytes, tmp_path) -> adapter.VerbRun:
    inp = tmp_path / "in.rec"
    inp.write_bytes(records.encode(records.from_raw_config(raw)))
    return adapter.run_verb(built_adapter("reference-c"), "compress", inp, tmp_path / "out.rec")
