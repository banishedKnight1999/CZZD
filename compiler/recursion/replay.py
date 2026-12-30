"""Check the full recursive circuit and scalar phase with FLINT intervals."""

import subprocess

import checker
import wire
from masks import calls, path, verify
from phase import extra
from tree import PHASE_BITS, base


def rows(u, n, p, out):
    if n == 3:
        blob = wire.decode(u)
        assert wire.encode(blob) == u and len(u) == wire.length(p)

        a, d = checker.reconstruct(checker.decode(blob))
        out.write(
            " ".join(format((x << 160) // d, "x") for r in zip(*a) for z in r for x in z) + "\n"
        )
        return 8
    b = n - 1
    d = 1 << b
    v = path(b)
    opened = b <= 5
    assert len(u["children"]) == 4 and len(u["walsh"]) == 3
    reset = v[-1][0] if opened else 0
    out.write(str(reset) + "\n")
    count = 0
    for k, w in enumerate(u["walsh"]):
        assert len(w) == d and all(type(x) == int for x in w)
        emitted = []
        mask = 0
        # For the left multiplexor apply the adjoint of the sequence with
        # negated angles. This places X_mask at the opposite end.
        for j, (c, neighbors) in enumerate(v):
            assert c == mask
            emitted.append((c, w[c]))
            for pair in range(0, len(neighbors), 2):
                q, r = neighbors[pair : pair + 2]
                assert (q ^ mask).bit_count() == (r ^ mask).bit_count() == 1 and q != r
                emitted.extend(((q, w[q]), (r, w[r])))
                count += 1
            if j == len(v) - 1 and opened and k != 1:
                break
            delta = mask ^ v[(j + 1) % len(v)][0]
            assert 1 <= delta.bit_count() <= 2
            mask ^= delta
            count += 1
        assert mask == (reset if k != 1 else 0)
        seq = []
        for x in range(d):
            m = sum((-a if (x & t).bit_count() % 2 else a) for t, a in emitted)
            assert m % d == 0 and abs(m // d) < 1 << 52
            seq.append(m // d)
        out.write(" ".join(map(str, seq)) + "\n")
    for child in reversed(u["children"]):
        count += rows(child, n - 1, p, out)
    return count


def dyadic(u):
    # Recover the exact binary64 value of every component. The common
    # denominator can include subnormals without any floating-point scaling.
    def level(x):
        return float(x).as_integer_ratio()[1].bit_length() - 1

    h = max(max(level(v.real), level(v.imag)) for v in u.flat)

    def num(x):
        a, b = float(x).as_integer_ratio()
        return a << (h + 1 - b.bit_length())

    return h, ((num(v.real), num(v.imag)) for v in u.flat)


def evaluate(book, matrix, bits=27):
    if not __debug__:
        raise RuntimeError("enable assertions")
    if type(bits) is not int or not 1 <= bits <= 150:
        raise ValueError("precision for the interval check")
    n = book["n"]
    p = book["p"]
    assert book["phase_bits"] == PHASE_BITS == 48
    if type(n) is not int or not 4 <= n <= 10 or type(p) is not int or p < 1:
        raise ValueError("tree size")
    for b in range(3, n):
        verify(b)
    if n < 9 and "correction" in book["tree"]:
        raise ValueError("extra correction")
    if n >= 9:
        from phase import program

        if program(n, book["tree"]["central_exponent"]) != book["tree"]["correction"]:
            raise ValueError("inconsistent central phase instructions")
    if matrix.shape != (1 << n, 1 << n):
        raise ValueError("target size")
    h, coords = dyadic(matrix)
    with subprocess.Popen(
        [str(base.parent / "build/check-tree")],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        text=True,
    ) as c:
        c.stdin.write(f"{n} {h} {PHASE_BITS} 160\n")
        c.stdin.write(" ".join(f"{x:x} {y:x}" for x, y in coords) + "\n")
        total = rows(book["tree"], n, p, c.stdin)
        if n >= 9:
            line = book["tree"]["correction"]
            c.stdin.write(str(len(line)) + "\n")
            for gate in line:
                op, *params = gate
                assert op in ("z", "zz", "h") and all(type(x) == int for x in params)
                assert len(params) in ((3, 6) if op == "zz" else (2,))
                if op == "zz":
                    total += 1
                if len(params) == 6:
                    op = "pair"
                c.stdin.write(" ".join(map(str, [op] + params)) + "\n")
        c.stdin.close()
        result = c.stdout.read()
        rc = c.wait()
        if rc == 3:
            raise ArithmeticError("whole-matrix distance exceeds the verification range")
        if rc:
            raise ArithmeticError("interval verification failed")
    leaves, k, err = result.strip().split(" ", 2)
    if int(k) > -bits:
        raise ArithmeticError(f"full circuit missed 2^(-{bits}), interval {err}")
    assert int(leaves) == 4 ** (n - 3) and calls(n) + extra(n) == total <= 4 ** (n - 1) - 2**n
    return dict(
        n=n, layers=total, leaves=int(leaves), frobenius_interval=err, strict_upper_exponent=int(k)
    )
