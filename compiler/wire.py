"""Bit encoding and exact verification for CZZD."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

from checker import _ratio, _read, need, pack, read_frame, verify


def length(p):
    return 63 * p + 569 + 2 * (p.bit_length() - 1)


def encode(blob):
    p, sign, fields = read_frame(blob)
    w = p + 9
    bits = (
        "0" * (p.bit_length() - 1)
        + format(p, "b")
        + str(int(sign < 0))
        + "".join(format(x % (1 << w), f"0{w}b") for x in fields)
    )
    need(len(bits) == length(p), "payload length")
    return bits


def decode(bits):
    need(isinstance(bits, str) and bits and not (set(bits) - set("01")), "expected a bit string")
    k = bits.find("1")
    need(0 <= k < len(bits).bit_length() and len(bits) > 2 * k + 1, "invalid gamma prefix")
    p = int(bits[k : 2 * k + 1], 2)
    need(length(p) == len(bits), "noncanonical bit length")
    base = 2 * k + 2
    w = p + 9
    half = 1 << (p + 8)
    fields = [(int(bits[j : j + w], 2) ^ half) - half for j in range(base, len(bits), w)]
    return pack(p, 1 - 2 * int(bits[base - 1]), fields)


def check(bits, target, p, rad=None):
    blob = decode(bits)
    need(p == blob[0], "precision mismatch")
    eta = Fraction(1, 1 << p)
    report = verify(blob, target, eta, eta / (1 << 37) if rad is None else rad)
    report.update(bits=len(bits))
    return report


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("target", type=Path)
    a.add_argument("bits", type=Path)
    a.add_argument("p", type=int)
    a.add_argument("--radius", type=_ratio)
    opt = a.parse_args()
    print(
        json.dumps(
            check(opt.bits.read_text().strip(), _read(opt.target), opt.p, opt.radius), indent=2
        )
    )
