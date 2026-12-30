"""Compile or independently check a supplied 4- to 10-qubit binary64 matrix.
A certificate covers the stored entries, including the scalar phase.
The upper recursion uses complex128. Output is contingent on a full check.
"""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compile8 import Engine
from replay import evaluate
from tree import synthesize


def read_matrix(src):
    a = np.load(src, allow_pickle=False)
    if not isinstance(a, np.ndarray) or a.ndim != 2 or a.dtype.kind not in ("c", "f"):
        raise ValueError("expected a floating-point NumPy matrix")
    if (a.dtype.kind == "c" and a.dtype.itemsize > 16) or (
        a.dtype.kind == "f" and a.dtype.itemsize > 8
    ):
        raise ValueError("expected binary64 components or smaller")
    n = len(a).bit_length() - 1
    if not 4 <= n <= 10 or a.shape != (1 << n, 1 << n):
        raise ValueError("expected a square matrix of order 16,32,...,1024")
    u = np.ascontiguousarray(a, dtype="<c16")
    if not np.isfinite(u).all() or np.abs(u).max() > 1 + 1e-6:
        raise ValueError("a unitary target must have finite entries of magnitude at most one")
    return u, hashlib.sha256(u.tobytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=Path)
    parser.add_argument("circuit", type=Path)
    parser.add_argument("--verify", action="store_true", help="read an existing circuit")
    parser.add_argument(
        "--bits", type=int, default=27, help="whole-circuit Frobenius tolerance is 2^(-bits)"
    )
    parser.add_argument("--leaf-bits", type=int, default=42, help="leaf compilation precision")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    if not args.verify and args.circuit.exists():
        parser.error("choose a new output path")
    if not 1 <= args.bits <= 150 or args.leaf_bits < 1:
        parser.error("invalid tolerance or leaf precision")
    u, fingerprint = read_matrix(args.target)
    if args.verify:
        book = json.loads(args.circuit.read_text())
        if book.get("matrix_sha256") != fingerprint:
            raise ValueError("different input matrix")
    else:
        with Engine() as e:
            book = synthesize(u, args.leaf_bits, e)
        book["matrix_sha256"] = fingerprint
    check = evaluate(book, u, args.bits)
    if not args.verify:
        with args.circuit.open("x") as fp:
            json.dump(book, fp, separators=(",", ":"))
    print(json.dumps(check, indent=2))


if __name__ == "__main__":
    main()
