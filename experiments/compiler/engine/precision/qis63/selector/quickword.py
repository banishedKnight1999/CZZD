"""A bounded-precision word proposal for a *given* pair of axes.

The caller supplies a rational unitary V and approximate real coordinates,
usually midpoints of a certified box. No axis search is run here. A success
certifies the decoded QIS66 word against the external target and tolerance.
It does not certify the input box or any intermediate branch decisions.
"""
from __future__ import annotations

from fractions import Fraction
import json
from math import gcd, lcm
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter

_ROOT = Path(__file__).resolve().parents[1]


def _direction(values, n):
    """Choose a bounded representative, preserving projective orientation."""
    values = tuple(map(Fraction, values))
    if len(values) != n or not any(values):
        raise ValueError(f"Need a nonzero real vector with {n} entries")
    d = lcm(*(z.denominator for z in values))
    integers = [int(d * z) for z in values]
    common = gcd(*integers)
    return [hex(z // common) for z in integers]


def _serialize(V, x, y):
    if len(V) != 8 or any(len(row) != 8 for row in V):
        raise ValueError("Expected an 8 by 8 rational matrix")
    A = [[(Fraction(re), Fraction(im)) for re, im in row] for row in V]
    d = lcm(*(z.denominator for row in A for pair in row for z in pair))
    matrix = [[[hex(int(z*d)) for z in pair] for pair in row] for row in A]
    return json.dumps([matrix, hex(d), _direction(x, 3), _direction(y, 2)])


def _selected_csd(raw, d, x, y):
    import balls as b
    import ball_csd
    from su8_certify_fast import _det

    # The rational unitary can have determinant different from one. On the
    # prescribed short Cayley path its argument is strictly between -pi and pi.
    # Take the principal inverse eighth root before the linked CSD phase lift.
    r, s = _det(raw)
    d8 = d**8
    if r*r+s*s != d8*d8 or (r == -d8 and not s):
        raise ValueError("Unusable determinant in the short-path phase chart")
    phase = b.c(b.q(r, d8), b.q(-s, d8))
    for _ in range(3):
        phase = b.circle_sqrt(phase)
    U = b.mat([[b.c(b.q(a, d), b.q(h, d)) for a, h in row]
               for row in raw]) * phase
    ux = b.basis(b.unit(b.vec(x)))
    u, v = b.unit(b.vec(y))
    uy = b.mat([[u, -v], [v, u]])
    P = b.kron(b.dag(uy), b.eye(4)) @ U @ b.kron(ux, b.eye(4))
    a0, a1, b0, cs, ss = ball_csd.simple_csd(P[:4, :4], P[4:, :4])
    b1 = (-b.diag(ss) @ b.dag(a0) @ P[:4, 4:]
          + b.diag(cs) @ b.dag(a1) @ P[4:, 4:])
    # Preserve the exact complementary central pattern for approximate axes.
    z = [b.c(c, s) for c, s in zip(cs, ss)]
    z0, z1 = [b.circle_sqrt(b.I*z[k]*z[3-k].conjugate()) for k in (0, 1)]
    return ball_csd.finalize(dict(
        blocks=(a0, a1, b0, b1), ux=ux, uy=uy,
        circles=(z0, z1, b.I*z1.conjugate(), b.I*z0.conjugate())))


def _recover(sel, p, diagnostics):
    """Recover only the supplied decomposition. No search or short circuits."""
    import balls as b
    import ball_left, ball_center, ball_right
    from direct_right import prepare_right

    q0, q1, q2, q3 = sel['Q']
    left = ball_left.prepare_left(q0, q1, alpha=b.q(1, 1 << (p+4)))
    right = prepare_right(q2, q3, left['zV'], p, diagnostics)
    diagnostics.update(left_relation=left['repair']['kind'],
                       right_degree=3, right_root_kind=right['root_witness']['kind'])
    L = ball_left.finish_left(left, right['m_R'])
    R = ball_right.finish_right(right, L['n_L'])
    M = ball_center.recover_center(sel['circles'], L['n_L'], L['m_L'], L['zL'],
                                   R['n_R'], R['m_R'], R['zE'], sel['phases'])

    def local(k):
        return [dict(kind='local', gates=[k, b.I2, b.I2])]

    word = (local(sel['uy']) + L['word_matrix_order'] + M['word_matrix_order']
            + R['word_matrix_order'] + local(b.dag(sel['ux'])))
    native = ball_center.lower_word(word)
    ks = native['local_layers']
    G = b.qmat(b.vec([1, -1, -1, 1]) / b.q(2))
    ks[8][0] = ks[8][0] @ (ks[5][0] @ b.dag(G))
    ks[0][0] = (b.dag(G) @ ks[3][0]) @ ks[0][0]

    # Midpoint integer directions have a common, positive, removable
    # denominator. No auxiliary sphere grid is needed before QIS66.
    from packet import _direction_fields, SKIP, ID, G as control
    from packet_v2 import pack_fields

    def mid(xs):
        return tuple(v.lo+v.hi for v in xs)

    def gate(j, k, op):
        if k == 0 and 0 < j < 8:
            return control if j in (3,5) else ID
        return mid(b.quat(op))

    layers = [[gate(j, k, g) for k, g in enumerate(layer)]
              for j, layer in enumerate(ks)]
    edges = [mid((z.real,z.imag))
             for j, layer in enumerate(native['interaction_layers'], 1)
             for k,z in enumerate(layer) if (j,k) not in SKIP]
    return pack_fields(*_direction_fields(layers, edges, (1 << (p+8))-1), p)


def _worker(p):
    # The existing interval backend fixes its scale and loads unqualified
    # module names at import. Run it in a fresh interpreter for each precision.
    import packet_v2  # bind the external schema before loading legacy interval modules
    sys.path[:0] = [str(_ROOT / "proposal" / "backend"), str(_ROOT / "proposal")]
    import balls
    matrix, den, x, y = json.load(sys.stdin)
    raw = [[tuple(int(k, 16) for k in pair) for pair in row] for row in matrix]

    def vector(data):
        a = [int(k, 16) for k in data]
        return [Fraction(k, max(map(abs, a))) for k in a]

    sel = _selected_csd(raw, int(den, 16), vector(x), vector(y))
    diagnostics = dict(working_bits=balls.BITS, csd_count=1, rounding='single_grid_midpoint_directions')
    blob = _recover(sel, p, diagnostics)
    return dict(payload=blob.hex(), diagnostics=diagnostics)


def compile_box(target, epsilon, V, x, y, radius=0, *, working_bits=None):
    """Return (bytes, report), raising on unresolved branches or rejection.

    V has Gaussian rational pairs as entries, x is a Bloch triple, and y is
    the real spinor (u, v) representing (2uv, 0, u²-v²)/(u²+v²).
    A failed proposal leaves the exact algebraic recovery available.
    """
    from qis_v2 import validate, verify
    start = perf_counter()
    p = validate(target, epsilon, radius)
    bits = max(1024, 8*p+768) if working_bits is None else working_bits
    if type(bits) is not int or bits < p+24:
        raise ValueError("Working precision must be an integer of at least p+24 bits")
    data = _serialize(V, x, y)
    result = subprocess.run(
        [sys.executable, "-B", "-m", "selector.quickword", str(p)], cwd=_ROOT,
        env=dict(os.environ, SU8_BITS=str(bits)), text=True,
        input=data, capture_output=True, check=False)
    if result.returncode:
        reason = result.stderr.strip().splitlines()
        raise ArithmeticError("Interval recovery failed: " +
                              (reason[-1] if reason else str(result.returncode)))
    proposal = json.loads(result.stdout)
    blob = bytes.fromhex(proposal["payload"])
    report = verify(blob, target, epsilon, radius)
    if not report['passed']:
        raise ArithmeticError("The selected axes did not yield an accepted v2 packet")
    report.update(route="finite_axes_checked_word",
                  elapsed_s=perf_counter()-start, **proposal["diagnostics"])
    return blob, report


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Internal worker. Use quickword.compile_box from Python.")
    print(json.dumps(_worker(int(sys.argv[1]))))
