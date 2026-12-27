"""Check the parity itineraries in CZZD Appendix C.2.

Python 3.10+, no external packages. The tests concern address coverage,
the two omitted resets and call counts, not noisy channels or SU(16) timing.
"""
from fractions import Fraction
from decimal import Decimal, localcontext

# Each stop is (current parity mask, adjacent masks). Each consecutive
# pair of adjacent masks takes one extra call while the center stays fixed.
SMALL = {
    3: [(0, (1, 2)), (4, ()), (7, (5, 6)), (3, ())],
    4: [(0, ()), (1, (5, 9)), (2, (6, 10)), (3, (7, 11)),
        (15, (13, 14)), (12, (8, 4))],
    5: [(0, (1, 2, 4, 16)), (10, (26, 8, 11, 14)), (15, (13, 31)),
        (7, (5, 6)), (19, (18, 3, 23, 27)), (25, (9, 17, 24, 29)),
        (28, (12, 30)), (20, (21, 22))],
}


def gray(i):
    return i ^ (i >> 1)


def hamming_cycle(h):
    """Nonzero r-bit columns label wires from 1 to h. Build a weight-3 basis."""
    assert h >= 3 and h & (h + 1) == 0
    basis = []
    for col in range(1, h + 1):
        e = col & -col
        if e != col:
            basis.append((1 << (col-1)) | (1 << (e-1)) | (1 << ((col ^ e)-1)))
    assert len(basis) == h - (h + 1).bit_length() + 1
    size = 1 << len(basis)
    center, path = 0, []
    for i in range(size):
        flip = gray(i) ^ gray((i+1) % size)
        assert flip.bit_count() == 1
        delta = basis[flip.bit_length()-1]
        relay = delta & -delta
        neighbors = tuple(center ^ (1 << j) for j in range(h) if 1 << j != relay)
        path.extend([(center, neighbors), (center ^ relay, ())])
        center ^= delta
    assert center == 0
    return path


def base_size(b):
    assert b >= 3
    return min(b, 5) if b < 7 else (1 << ((b+1).bit_length()-1)) - 1


def path_for(b):
    h = base_size(b)
    base = SMALL[h] if h in SMALL else hamming_cycle(h)
    path = []
    for i in range(1 << (b-h)):
        top = gray(i) << h
        for center, neighbors in (reversed(base) if i % 2 else base):
            path.append((top ^ center, tuple(top ^ n for n in neighbors)))
    return path


def cost(b):
    h = base_size(b)
    ch = {3: 6, 4: 11, 5: 20}.get(h, (1 << (h-1)) + (1 << h)//(h+1))
    return ch << (b-h)


def check_path(b, path, expected):
    assert path[0][0] == 0
    seen = bytearray(1 << b)
    moves, writes = 0, 0
    for index, (center, neighbors) in enumerate(path):
        next_center = path[(index+1) % len(path)][0]
        assert (center ^ next_center).bit_count() in (1, 2)
        moves += 1
        assert len(neighbors) % 2 == 0
        writes += len(neighbors)//2
        for n in neighbors:
            assert (center ^ n).bit_count() == 1
        for address in (center, *neighbors):
            assert 0 <= address < 1 << b
            assert not seen[address], (b, address)
            seen[address] = 1
    assert all(seen) and moves + writes == expected
    return moves, writes


def check_resets():
    # Entrywise evaluation of X_a H Z_a = H, with sqrt(2) omitted on
    # both sides. Its transpose proves the second, oppositely oriented cut.
    for a in (0, 1):
        for j in (0, 1):
            for k in (0, 1):
                assert (-1)**((j ^ a)*k + a*k) == (-1)**(j*k)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all proof checks execute.")
    check_resets()
    check_path(3, hamming_cycle(3), 6)
    for b in range(3, 17):
        move, write = check_path(b, path_for(b), cost(b))
        print(f'b={b:2d}  moves={move:6d}  writes={write:6d}  calls={cost(b):6d}')
    layers = [8]
    for n in range(4, 8):
        layers.append(4*layers[-1] + 3*cost(n-1) - 2)
    assert layers == [8, 48, 223, 950, 3918]
    print("L3 through L7:", layers)
    # For b > B, 3*c_b-2 is positive and at most 15*2^b/8.
    B = 80
    lo = 8 + sum(Fraction(3*cost(b)-2, 4**(b-2)) for b in range(3, B+1))
    hi = lo + Fraction(30, 2**B)
    with localcontext() as ctx:
        ctx.prec = 42
        scale = 10**20
        lower = Decimal(int(lo*scale))/scale
        upper = Decimal(int(hi*scale)+1)/scale
        print("Normalized coefficient in", (str(lower), str(upper)))
    for label, baseline in [('closed Gray', 20), ('Gray, two resets removed', Fraction(58,3)),
                            ('serial Block-ZXZ', Fraction(88,3))]:
        print(f'{label}: {100*float(1-lo/baseline):.5f}% reduction')


if __name__ == "__main__":
    main()
