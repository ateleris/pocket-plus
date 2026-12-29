"""Small synthetic Yellow Book encoder inputs for the rule checker and real adapters."""

from collections.abc import Iterable


def raw_config(f: int, packets: Iterable[tuple[int, bytes]], mask: bytes | None = None) -> bytes:
    """Pack (flag, field) pairs verbatim, including any deliberately invalid padding."""
    if mask is None:
        mask = bytes((f + 7) // 8)
    body = b"".join(bytes([flag]) + field for flag, field in packets)
    return f.to_bytes(4, "big") + mask + body
