"""Walsh signs visited by a multiplexed Z rotation. Bit zero denotes A."""

from functools import lru_cache

# Switches, relabeling A through G between rounds, number of rounds.
ROUNDS = {
    4: ("A AB A CD AB CD", "ABCD", 1),
    5: ("AE BC E BD", "ABCDE", 2),
    6: ("A BE AC AF B DF BE", "ABCDFE", 2),
    7: ("AF B CD", "ECADBGF", 8),
}


def short_path(b):
    """Supply the missing terms in pairs around a visited sign."""
    switches, rename, rounds = ROUNDS[b]
    letters = "ABCDEFG"[:b]
    rename = str.maketrans(letters, rename)
    centers = {}
    mask = 0
    for _ in range(rounds):
        for word in switches.split():
            assert mask not in centers
            centers[mask] = []
            mask ^= sum(1 << letters.index(ch) for ch in word)
        switches = switches.translate(rename)
    assert mask == 0

    def by_letters(x):
        return x.bit_count(), tuple(j for j in range(b) if x >> j & 1)

    rest = sorted(set(range(1 << b)).difference(centers), key=by_letters)
    while rest:
        x = rest.pop(0)
        y, c = next(
            (y, c) for y in rest for c in centers if (x ^ c).bit_count() == (y ^ c).bit_count() == 1
        )
        centers[c].extend((x, y))
        rest.remove(y)
    return tuple((c, tuple(xs)) for c, xs in centers.items())


def cb(b):
    if b < 3:
        raise ValueError("at least three controls")
    if b <= 5:
        return {3: 6, 4: 11, 5: 20}[b]
    if b <= 14:
        return 39 if b == 6 else 76 << (b - 7)
    return (1 << (b - 1)) + (1 << (b - ((b + 1).bit_length() - 1)))


def hamming(h):
    """Gray cycle through a basis of kernel vectors of Hamming weight 3."""
    if (h + 1) & h or h < 3:
        raise ValueError("h must be 2^r - 1")
    gen = []
    for j in range(1, h + 1):
        t = j & -j
        if j == t:
            continue
        gen.append((1 << (j - 1)) | (1 << (t - 1)) | (1 << ((j ^ t) - 1)))
    c = 0
    for i in range(1 << len(gen)):
        j = i + 1
        change = gen[min((j & -j).bit_length() - 1, len(gen) - 1)]
        first = change & -change
        yield c, [c ^ (1 << k) for k in range(h) if (1 << k) != first]
        yield c ^ first, []
        c ^= change
    assert c == 0


@lru_cache(maxsize=8)
def path(b):
    if b < 3:
        raise ValueError("at least three controls")
    if b == 3:
        return ((0, (1, 2)), (4, ()), (7, (5, 6)), (3, ()))
    if b in ROUNDS:
        return short_path(b)
    h = (1 << ((b + 1).bit_length() - 1)) - 1
    if h == b:
        return tuple((t, tuple(e)) for t, e in hamming(h))
    small = path(h)
    out = []
    for i in range(1 << (b - h)):
        high = (i ^ (i >> 1)) << h
        for t, e in reversed(small) if i % 2 else small:
            out.append((high | t, tuple(high | x for x in e)))
    return tuple(out)


def verify(b):
    """Check exact coefficients, arbitrary rotations and target-wire reset."""
    v = path(b)
    assert v[0][0] == 0
    flags = bytearray(1 << b)
    cost = 0
    links = 0
    mask = 0
    edges = 0
    for i, (j, nums) in enumerate(v):
        assert j == mask and not flags[j]
        flags[j] = 1
        assert len(nums) % 2 == 0
        for k in nums:
            assert not flags[k] and (k ^ j).bit_count() == 1
            flags[k] = 1
        cost += len(nums) // 2
        delta = j ^ v[(i + 1) % len(v)][0]
        assert 1 <= delta.bit_count() <= 2
        links += 1
        edges += delta.bit_count()
        mask ^= delta
    assert mask == 0 and not edges % 2 and all(flags) and links + cost == cb(b)
    return dict(b=b, centers=links, pairs=cost, closed=cost + links, edges=edges)


def calls(n):
    if n < 3:
        raise ValueError("at least three qubits")
    q = 8
    for b in range(3, n):
        q = 4 * q + 3 * cb(b) - 2 * int(b <= 5)
    return q


def counts(n):
    """Table D.1. Include the phase correction above eight qubits."""
    from phase import extra

    leaves = 4 ** (n - 3)
    parallel = calls(n) + extra(n)
    qsd = (23 * 4 ** (n - 2) + 4) // 3 - 3 * 2 ** (n - 1)
    zxz = qsd - (4 ** (n - 2) - 1) // 3
    gray = 20 * leaves - 3 * 2 ** (n - 1)
    return {
        "QSD": qsd,
        "Block-ZXZ": zxz,
        "One boundary merge": zxz - 1,
        "Two-qubit leaves": parallel + 7 * leaves,
        "Gray": gray,
        "Gray, two open paths": gray - 2 * (leaves - 1) // 3,
        "Closed-form bound": 4 ** (n - 1) - 2**n,
        "Parallel rotations": parallel,
    }


if __name__ == "__main__":
    from fractions import Fraction

    for b in range(3, 16):
        verify(b)
    table = [counts(n) for n in range(3, 8)]
    print("Construction", *range(3, 8), sep="\t")
    for label in table[0]:
        print(label, *(row[label] for row in table), sep="\t")
    cutoff = 50
    lo = Fraction(calls(cutoff + 1), 4 ** (cutoff - 2))
    hi = lo + Fraction(30, 2**cutoff)
    assert round(lo, 11) == round(hi, 11)
    print(f"Limit per three-qubit leaf: {float(lo):.11f}")
