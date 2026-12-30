"""Special-unitary normalization and exact defect tests for three-qubit blocks."""

import checker as codec
import mpmath as mp


def input_radius(target, P):
    """Exact defect bounds for a nearby SU(8) reference."""
    cols, d = codec._target(target)
    sq = lambda v: v[0] ** 2 + v[1] ** 2
    defect = 0
    for i, left in enumerate(cols):
        for j, right in enumerate(cols):
            g = (-d * d * int(i == j), 0)
            for (x, y), z in zip(left, right):
                g = codec._add(g, codec._mul((x, -y), z))
            defect += sq(g)
    minors = [(1, 0)]
    for subset in range(1, 256):
        r = subset.bit_count() - 1
        det = (0, 0)
        for j in range(8):
            if subset & (1 << j):
                term = codec._mul(cols[j][r], minors[subset ^ (1 << j)])
                if (subset >> (j + 1)).bit_count() % 2:
                    term = (-term[0], -term[1])
                det = codec._add(det, term)
        minors.append(det)
    det_defect = sq(codec._add(minors[-1], (-(d**8), 0)))
    assert defect << (2 * (P + 39)) < d**4
    assert det_defect << (2 * (P + 39)) < d**16


def leaf(m, p):
    with mp.workprec(2 * p + 240):
        v = mp.matrix(m.tolist())
        for _ in range(3):
            v = (v + (v.H) ** (-1)) / 2
        phase = mp.exp(mp.j * mp.arg(mp.det(v)) / 8)
        v = v / phase
        den = 1 << (p + 100)

        def parts(f):
            return [[int(mp.nint(f(v[k, l]) * den)) for l in range(8)] for k in range(8)]

        t = dict(real_numerators=parts(mp.re), imag_numerators=parts(mp.im), denominator=den)
    input_radius(t, p)
    return dict(target=t, phase=[float(phase.real), float(phase.imag)], p=p)
