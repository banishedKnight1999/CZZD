"""Self-describing QIS66 v2 frames, with phase-sensitive rational decoding.

Wire format: ASCII "QIS66", byte 2, minimal unsigned LEB128 p > 0,
a big-endian zero-padded payload, and SHA-256 of all preceding bytes.
After the high padding come one sign bit and 66 signed (p+9)-bit fields
in the v1 order. The most negative code is reserved except as the first
field with all remaining fields zero, denoting the scalar +/-I.

The checksum detects corruption. It neither authenticates packets nor
certifies a target error. Verify the decoded word against the target.
"""
from hashlib import sha256
from hmac import compare_digest

import packet as _v1
from packet import require

VERSION = "su8-qis66-v2"
_PREFIX = b"QIS66\x02"
_DIGEST = sha256().digest_size


def _precision(p):
    require(type(p) is int and p >= 1, "positive integer p required")
    return p


def cost(p):
    """Exact byte counts, including the header and integrity trailer."""
    w = _precision(p) + 9
    bits = 1 + 66*w
    payload = (bits+7)//8
    header = len(_PREFIX) + (p.bit_length()+6)//7
    return dict(p=p, query_bits=p+37, coordinate_bits=w, payload_bits=bits,
                padding_bits=8*payload-bits, payload_bytes=payload,
                header_bytes=header, digest_bytes=_DIGEST,
                packet_bytes=header+payload+_DIGEST,
                max_A=8, max_K=9, edge_slots=22)


def _varint(p):
    buf = bytearray()
    while p >= 128:
        buf.append((p & 127) | 128)
        p >>= 7
    buf.append(p)
    return bytes(buf)


def _read_header(raw):
    require(raw.startswith(_PREFIX), "bad QIS66 magic or unsupported version")
    # Even the payload alone has more than p bytes. Reject an impossible
    # varint before creating large integers or shifting by untrusted counts.
    p = 0
    for shift in range(0, len(raw).bit_length(), 7):
        pos = len(_PREFIX) + shift//7
        require(pos < len(raw), "truncated precision")
        b = raw[pos]
        p |= (b & 127) << shift
        if b < 128:
            require(p > 0 and (not shift or b != 0), "noncanonical precision")
            return p
    raise ValueError("oversized precision")


def pack_fields(sign, fields, p):
    """Frame chart integers directly, without a second rounding.

    sign is the parity bit (0 or 1). The caller supplies all 66 coordinates
    already rounded at N = 2**(p+8)-1, or the scalar sentinel.
    """
    w = _precision(p) + 9
    require(type(sign) is int and sign in (0, 1), "invalid phase bit")
    fields = tuple(fields)
    require(len(fields) == 66, "wrong field count")
    require(all(type(t) is int for t in fields), "integer fields required")
    n = (1 << (w-1)) - 1
    if fields[0] == -n-1:
        require(not any(fields[1:]), "invalid scalar sentinel")
    else:
        require(all(-n <= t <= n for t in fields), "reserved or out-of-range field")
    body = _v1._encode_payload(sign, fields, w)
    message = _PREFIX + _varint(p) + body
    return message + sha256(message).digest()


def pack(word, p):
    """Gauge and round a rational v17 or decoded QIS66 word, then frame it.

    Projecting already rounded interface gates can change the represented
    unitary. Recheck any such proposal after decoding.
    """
    n = (1 << (_precision(p)+8)) - 1
    return pack_fields(*_v1._field_values(word, n), p)


def _parse(blob, p=None):
    require(isinstance(blob, (bytes, bytearray, memoryview)), "binary packet required")
    raw = bytes(blob)
    encoded_p = _read_header(raw)
    if p is not None:
        require(encoded_p == _precision(p), "precision mismatch")
    c = cost(encoded_p)
    require(len(raw) == c["packet_bytes"], "incorrect packet length")
    digest = raw[-_DIGEST:]
    require(compare_digest(sha256(raw[:-_DIGEST]).digest(), digest),
            "QIS66 checksum mismatch")
    body = raw[c["header_bytes"]:-_DIGEST]
    sign, fields = _v1._parse_payload(body, c["coordinate_bits"])
    return c, sign, fields, digest


def unpack(blob, p=None):
    """Validate the frame and reconstruct an exact rational word."""
    c, sign, fields, _ = _parse(blob, p)
    return _v1._decode_fields(sign, fields, c["coordinate_bits"])


def inspect_packet(blob):
    """Check all framing and field constraints, without evaluating a circuit."""
    c, sign, fields, digest = _parse(blob)
    scalar = fields[0] == -(1 << (c["coordinate_bits"]-1))
    return dict(c, format=VERSION, version=2, sign_bit=sign, scalar=scalar,
                A_count=0 if scalar else 8, header_payload_sha256=digest.hex())


def from_v1(blob, p):
    """Transcode a raw v1 payload at external precision p. Replay is required."""
    _precision(p)
    return pack(_v1.unpack(blob, p), p)


def local_packets(target, p):
    """Yield at most two phase choices for a tensor-product proposal."""
    n = (1 << (_precision(p)+8)) - 1
    for sign, fields in _v1._local_fields(target, n):
        yield pack_fields(sign, fields, p)
