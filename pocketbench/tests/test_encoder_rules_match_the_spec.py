"""encoder_rules.py against pocketplus's functional specification.

pocketplus-scala refuses exactly the input outside EncoderState.paramsInvariant and
Encoder.paramsTraceValid, so the packet where it stops must be the packet where encoder_rules finds
the first broken rule. Padding is left out: it belongs to the yellow-book byte format, which the specification never
sees.
"""

from __future__ import annotations

import pytest

from pocketbench import adapter, records
from pocketbench.encoder_rules import first_violation
from tests.conftest import built_adapter

F = 8
FLAGS = {"none": 0x00, "r": 0x10, "f": 0x40, "f+r": 0x50}


def _vector(flags: list[int], f: int = F) -> bytes:
    stride = (f + 7) // 8
    return f.to_bytes(4, "big") + bytes(stride) + b"".join(bytes([fl]) + bytes(stride) for fl in flags)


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


def _check(data: bytes, tmp_path) -> None:
    d = built_adapter("pocketplus-scala")
    inp = tmp_path / "in.rec"
    inp.write_bytes(records.encode(records.from_raw_config(data)))
    run = adapter.run_verb(d, "compress", inp, tmp_path / "out.rec")
    v = first_violation(data)
    packets = len(records.from_raw_config(data).records) - 1
    assert run.summary is not None, run.stderr
    assert run.summary["records_out"] == (v.t if v else packets), (v, run.summary)
    assert (run.summary["stopped_at"] is None) == (v is None), (v, run.summary)
