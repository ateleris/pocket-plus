"""Exercise the Scala decoder on lost, corrupted, truncated and mislabelled packets without the licensed suite.

The tests on lost and corrupted packets also run on the C generated from the Scala, for a known F, and the
tests on the declared length on the other adapters that follow these rules."""

from __future__ import annotations

import pytest

from pocketbench import adapter, records
from tests.conftest import built_adapter

DECODED, FAILED, LOST = records.STATUS_DECODED, records.STATUS_UNDECODABLE, records.STATUS_LOST
SYNC, MASK_ONLY, INPUT_ONLY = 0x50, 0x40, 0x10  # f_t and r_t, f_t, r_t; all with R_t = 0
UNKNOWN_F, KNOWN_F = 0, 1
SCALA = "pocketplus-scala"
GENERATED_C = "pocketplus"  # it has to be given F
stops_at_invalid_lengths = pytest.mark.parametrize("impl", [SCALA, "reference-c", "pocketrust-u64"])
known_or_not = pytest.mark.parametrize(
    ("impl", "f"), [(SCALA, UNKNOWN_F), (SCALA, KNOWN_F), (GENERATED_C, KNOWN_F)],
    ids=["F-unknown", "F-known", f"{GENERATED_C}-F-known"])

# Inputs of one bit, with M_0 = 0. The third packet decodes to 0 instead of 1 from the state after the first.
FLAGS = [SYNC, 0x20, 0x60, SYNC, 0x00]
INPUTS = [0, 1, 1, 0, 1]
FIELDS = [bytes([i << 7]) for i in INPUTS]


@known_or_not
def test_all_packets_received(impl, f, tmp_path):
    assert _decode(f, _packets(tmp_path), tmp_path, impl) == (1, FIELDS)


@known_or_not
@pytest.mark.parametrize("missed", ["lost", "corrupted"])
def test_nothing_is_decoded_from_a_missed_packet_to_the_next_synchronization(impl, f, missed, tmp_path):
    """All packets have R_t = 0, and the mask changes at the missed step: V_t = 0 does not cover the loss."""
    packets = _packets(tmp_path)
    if missed == "lost":
        packets[1], status = records.Record(1, 0, b""), LOST
    else:
        packets[1], status = records.Record(0, 10, b"\xff\xc0"), FAILED
    assert _decode(f, packets, tmp_path, impl) == (1, [FIELDS[0], status, FAILED, *FIELDS[3:]])


@known_or_not
def test_nothing_is_decoded_before_the_first_synchronization(impl, f, tmp_path):
    assert _decode(f, _packets(tmp_path)[1:], tmp_path, impl) == (1, [FAILED, FAILED, *FIELDS[3:]])


def test_a_packet_with_the_mask_alone_is_not_decoded_first(tmp_path):
    packets = _packets(tmp_path, flags=[SYNC, MASK_ONLY, SYNC], fields=[b"\x80"] * 3)
    assert _decode(UNKNOWN_F, packets[1:], tmp_path) == (1, [FAILED, b"\x80"])


def test_a_packet_with_the_input_alone_is_decoded_but_does_not_synchronize(tmp_path):
    """r_t = 1 gives F and I_t, but not the mask: the next packet, which has neither, is not decoded."""
    packets = _packets(tmp_path, flags=[SYNC, INPUT_ONLY, 0x00, SYNC], fields=[b"\x80"] * 4)
    assert _decode(UNKNOWN_F, packets[1:], tmp_path) == (1, [b"\x80", FAILED, b"\x80"])


@known_or_not
def test_a_packet_is_decoded_after_a_loss_that_its_robustness_covers(impl, f, tmp_path):
    """With R_t = 1, a packet is decoded when the one before it was lost, and not when two were (the mask
    changes at each of the steps before, so V_t = R_t)."""
    f_bits, flags = 8, [0x51, 0x51, 0x01, 0x01, 0x01, 0x01]
    fields = [bytes([b]) for b in (0x00, 0x80, 0xc0, 0xe0, 0xf0, 0xf8)]  # one more bit changes at each step
    packets = _packets(tmp_path, flags=flags, fields=fields, f=f_bits)
    lost = records.Record(1, 0, b"")
    known = f_bits if f == KNOWN_F else UNKNOWN_F
    one = [*packets[:3], lost, *packets[4:]]
    assert _decode(known, one, tmp_path, impl) == (8, [*fields[:3], LOST, *fields[4:]])
    two = [*packets[:3], lost, lost, packets[5]]
    assert _decode(known, two, tmp_path, impl) == (8, [*fields[:3], LOST, LOST, FAILED])


@pytest.mark.parametrize("impl", [SCALA, GENERATED_C])
def test_a_synchronization_packet_for_another_f_is_refused(impl, tmp_path):
    assert _decode(2, _packets(tmp_path)[:1], tmp_path, impl) == (2, [FAILED])


def test_f_is_read_from_a_packet_cut_after_the_count(tmp_path):
    """A packet cut inside I_t is rejected, but it gives F (yellow book). Cut before the end of COUNT(F), it
    gives nothing."""
    field = bytes(5) + b"\x10"
    (packet,) = _packets(tmp_path, flags=[SYNC], fields=[field], f=44)
    count_end = 20  # h_t: 7 bits, q_t: 3 bits, the flag r_t, then COUNT(44) on 9 bits
    assert packet.bits == count_end + 44
    cut = [records.Record(0, n, packet.payload[:(n + 7) // 8]) for n in range(1, packet.bits)]
    before, after = cut[:count_end - 1], cut[count_end - 1:]
    assert _decode(UNKNOWN_F, before, tmp_path) == (0, [FAILED] * len(before))
    assert _decode(UNKNOWN_F, after[:1], tmp_path) == (44, [FAILED])
    assert _decode(UNKNOWN_F, cut, tmp_path) == (44, [FAILED] * len(cut))
    assert _decode(UNKNOWN_F, [*cut, packet], tmp_path) == (44, [FAILED] * len(cut) + [field])


@stops_at_invalid_lengths
@pytest.mark.parametrize("declared", [0, 622_628])
def test_decoding_stops_at_an_invalid_declared_length(impl, declared, tmp_path):
    first, *rest = _packets(tmp_path)
    bad = records.Record(0, declared, bytes(records.payload_bytes(declared)))
    _assert_stops_at_the_second_packet(impl, [first, bad, *rest], tmp_path)


@stops_at_invalid_lengths
@pytest.mark.parametrize("end", [
    b"\x00\x00\x00", b"\x00\x00\x00\x00\x0d", b"\x00\x00\x00\x00\x0d\x81",
    b"\x00\xff\xff\xff\xff\x81\xa0",
], ids=["in-the-length", "after-the-length", "in-the-packet", "huge-length"])
def test_decoding_stops_at_a_packet_cut_off_by_the_end_of_the_input(impl, end, tmp_path):
    first = _packets(tmp_path)[0]
    data = b"\x00" + first.bits.to_bytes(4, "big") + first.payload + end
    _assert_stops_at_the_second_packet(impl, records.from_124_config(data).records, tmp_path)


@stops_at_invalid_lengths
def test_decoding_goes_on_after_the_largest_declared_length(impl, tmp_path):
    largest = records.Record(0, 622_627, b"\x80" + bytes(77_828))  # f_t = r_t = 0
    assert _decode(UNKNOWN_F, [largest, *_packets(tmp_path)], tmp_path, impl) == (1, [FAILED, *FIELDS])


def _assert_stops_at_the_second_packet(impl, packets, tmp_path) -> None:
    run = _run_verb("decompress", records.Container(UNKNOWN_F, tuple(packets)), tmp_path, impl)
    assert run.returncode == 0 and run.summary["stopped_at"] == 1, run.reason
    assert run.reason.startswith("stopped: codec error")
    assert run.output == records.Container(1, (records.Record(DECODED, 1, FIELDS[0]),))


def _packets(tmp_path, flags=FLAGS, fields=FIELDS, f=1) -> list[records.Record]:
    mask = records.Record(0, f, bytes((f + 7) // 8))
    inputs = [records.Record(flag, f, field) for flag, field in zip(flags, fields, strict=True)]
    out = _run("compress", records.Container(f, (mask, *inputs)), tmp_path)
    assert len(out.records) == len(flags)
    return list(out.records)


def _decode(f: int, packets: list[records.Record], tmp_path,
            impl: str = SCALA) -> tuple[int, list[bytes | int]]:
    """The trailer F, and for each packet the decoded field, or the status if there is none."""
    out = _run("decompress", records.Container(f, tuple(packets)), tmp_path, impl)
    return out.f, [r.payload if r.kind == DECODED else r.kind for r in out.records]


def _run(verb: str, container: records.Container, tmp_path, impl: str = SCALA) -> records.Container:
    run = _run_verb(verb, container, tmp_path, impl)
    assert run.completed, run.reason
    return run.output


def _run_verb(verb: str, container: records.Container, tmp_path, impl: str) -> adapter.VerbRun:
    inp = tmp_path / "in.rec"
    inp.write_bytes(records.encode(container))
    return adapter.run_verb(built_adapter(impl), verb, inp, tmp_path / "out.rec")
