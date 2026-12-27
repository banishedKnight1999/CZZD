"""Simple CSD with an orthonormal input and linked phases."""
from balls import *


def simple_csd(upper, lower):
    h = dag(upper) @ upper
    values, columns = eig_herm(h)
    if len(values) != 4 or not (values[0] > 0 and values[3] < 1 and
                               all(values[i] < values[i+1] for i in range(3))):
        raise Unresolved('Strictly ordered protected squared cosines required')
    lam = tuple(reversed(values))
    u = columns[:, ::-1].copy()
    # Fix the first nonzero coordinate of each eigenvector.
    # An ambiguous zero cannot be skipped over. It triggers refinement.
    for j in range(4):
        for z in u[:, j]:
            if z.real.lo == z.real.hi == z.imag.lo == z.imag.hi == 0:
                continue
            if z.real.lo <= 0 <= z.real.hi and z.imag.lo <= 0 <= z.imag.hi:
                raise Unresolved('Generalized eigenvector phase pivot undecided')
            u[:, j] = u[:, j] * (z.conjugate()/abs(z))
            break
        else:
            raise Unresolved('Missing generalized eigenvector phase pivot')
    cs = tuple(sqrt(x) for x in lam)
    ss = tuple(sqrt(1-x) for x in lam)
    a0 = upper @ u @ diag([1/x for x in cs])
    a1 = lower @ u @ diag([1/x for x in ss])
    b0 = dag(u)
    return a0, a1, b0, cs, ss


def _dets(blocks):
    # The source determinant correction ensures that the product is exactly 1.
    d0, d1, d2 = (det(a) for a in blocks[:3])
    return d0, d1, d2, (d0*d1*d2).conjugate()


def finalize(candidate):
    """Linked fourth-root phases for the selected single CSD."""
    raw = tuple(candidate['blocks'])
    dets = _dets(raw)
    phases = [circle_sqrt(circle_sqrt(d)) for d in dets[:3]]
    phases.append((phases[0]*phases[1]*phases[2]).conjugate())
    qs = tuple(v*z.conjugate() for v, z in zip(raw, phases))
    return dict(Q=qs, Q0=qs[0], Q1=qs[1], Q2=qs[2], Q3=qs[3],
                raw_blocks=raw, raw_determinants=dets, phases=tuple(phases),
                circles=tuple(candidate['circles']), ux=candidate['ux'], uy=candidate['uy'],
                left_relative=qs[1] @ dag(qs[0]), right_relative=dag(qs[2]) @ qs[3],
                path_evidence=candidate.get('path_evidence'))
