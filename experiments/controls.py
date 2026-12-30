"""Echo durations, local rotations and atom transport."""

import itertools
import math
from functools import lru_cache, reduce

import numpy as np
from scipy.optimize import brentq

A = np.pi / 4


@lru_cache(None)
def gamma(p, k):
    # Solve directly for the average state infidelity of the two-atom test channel.
    ref = lambda g: 1 - (4 + (1 + 2 * math.exp(-(0.5 + k) * g) + math.exp(-g)) ** 2) / 20
    g = brentq(lambda rate: ref(rate) - p, 0, 1, xtol=1e-16)
    assert abs(ref(g) - p) < 2e-15
    return g


@lru_cache(None)
def masks(n):
    d = 2**n
    m = np.arange(d * d)
    r, c = divmod(m, d)
    b = (np.arange(d)[:, None] >> np.arange(n - 1, -1, -1)) & 1
    zz = {
        (i, j): (1 - 2 * b[:, i]) * (1 - 2 * b[:, j])
        for i, j in itertools.combinations(range(n), 2)
    }
    blocks = []
    for i in range(n):
        gg = m[(b[r, i] == 0) & (b[c, i] == 0)]
        ee = m[(b[r, i] == 1) & (b[c, i] == 1)]
        off = m[b[r, i] != b[c, i]]
        assert np.all(gg + (1 << (n - 1 - i)) * (d + 1) == ee)
        blocks.append((gg, ee, off))
    return zz, blocks


def schedule(raw, n):
    zz, _ = masks(n)
    edges = list(zz)
    # Lattice optimization via edge magnitudes, followed by evaluation of all
    # equivalent representatives close enough for the minimum.
    folded = raw - np.round(raw / (2 * A)) * 2 * A
    wires = sorted(set(itertools.chain.from_iterable(e for e, v in zip(edges, folded) if v != 0)))
    assert len(wires) in (0, 2, 3)
    ph = sum(ang * zz[e] for e, ang in zip(edges, raw))
    if not wires:
        # An empty interaction needs no exposure. Preserve any local Z products.
        times = []
    elif len(wires) == 2:
        pair = tuple(wires)
        x = folded[edges.index(pair)]
        times = [(abs(x) / A, None if x > 0 else wires[0])]
        best = abs(x) / A
    else:
        ab = list(itertools.combinations(wires, 2))
        t = [folded[edges.index(e)] / A for e in ab]
        u, v, w = sorted(map(abs, t))
        best = v + min(w + u, 2 - w - u) if math.prod(t) < 0 else w + v - u
        for l in itertools.product((0, 1, -1), repeat=3):
            x, y, z = [a + 2 * b for a, b in zip(t, l)]
            dots = (x + y + z, z - x - y, y - x - z, x - y - z)
            T = -min(dots)
            if T <= best + 1e-13:
                break
        assert abs(T - best) < 2e-13
        times = [((T + f) / 4, r) for f, r in zip(dots, [None] + wires) if (T + f) / 4 > 1e-13]
    assert 1 <= len(times) <= 3 if wires else not times
    seg = []
    for dt, xwire in times:
        ang = (
            A
            * dt
            * sum(zz[e] * (-1 if xwire in e else 1) for e in itertools.combinations(wires, 2))
        )
        ph = ph - ang
        seg.append((dt, xwire, np.exp(1j * ang)))
    corr = np.exp(1j * ph)
    # Check that the correction really is a local product of Z powers, up to phase.
    rel = corr / corr[0]
    assert np.max(abs(rel**2 - 1)) < 5e-13
    for i in range(2**n):
        assert abs(rel[i] - math.prod(rel[1 << j] for j in range(n) if i & (1 << j))) < 5e-13
    return set(wires), seg, corr


def prepare(U, th, K, phase, sch):
    n = len(U).bit_length() - 1
    last = set()
    steps = []
    W = K[0].copy()
    nseg = changes = 0
    total = exposure = 0.0
    for row, L in zip(th, K[1:]):
        active, seg, corr = schedule(row, n)
        moving = (active ^ last) if n == 3 and sch in ("zxz", "qsd") and last else set()
        last = active
        assert len(moving) in [0, 2]
        changes += int(bool(moving))
        for dt, wire, P in seg:
            total += dt
            exposure += len(active) * dt
            nseg += 1
            W = P[:, None] * W
        L = L * corr[None, :]
        W = L @ W
        steps.append((moving, active, seg, L))
    ideal = float(np.linalg.norm(phase * W - U, 2))
    assert ideal < 3e-9, ideal
    return (n, K[0], steps, U), dict(
        ideal_op=ideal, echo=total, exposure=exposure, switches=changes, segments=nseg
    )


D2 = np.eye(2)
X = np.array([[0.0, 1.0], [1.0, 0.0]])
Z = np.diag([1.0, -1.0])
Y = 1j * X @ Z


def kron(a):
    return reduce(np.kron, a)


def conj(A):
    return np.kron(A, A.conj())


def lift(k, M):
    return kron([M if i == k else D2 for i in range(3)])


I64 = np.eye(64)
XG = [lift(i, X) for i in range(3)]
ZG = [lift(i, Z) for i in range(3)]
ALL = np.diag(ZG[0] @ ZG[1] + ZG[0] @ ZG[2] + ZG[1] @ ZG[2])
perm = np.arange(64).reshape([2] * 6).transpose(0, 3, 1, 4, 2, 5).reshape(-1)
inv = np.argsort(perm)


def channel_on_wires(matrices):
    return kron(matrices)[inv][:, inv]


def local_support(K):
    # A tensor factor is a scalar iff it commutes with both generators.
    dx = [max(abs(G @ K - K @ G).max() for G in pair) for pair in zip(XG, ZG)]
    assert not any(1e-11 < x < 1e-9 for x in dx), dx
    return tuple(i for i, x in enumerate(dx) if x > 1e-10)


@lru_cache(None)
def local_error(sites, r):
    # Depolarizing channel of one-qubit average infidelity r.
    ch = (1 - 1.5 * r) * np.eye(4) + 0.5 * r * (conj(X) + conj(Y) + conj(Z))
    assert abs(1 - (2 + ch.trace()) / 6 - r) < 2e-15
    return channel_on_wires([ch if i in sites else np.eye(4) for i in range(3)])


@lru_cache(None)
def damp(t, k):
    g = gamma(0.005, k)
    d = np.exp(-t * g)
    p = 0.5 * (1 - np.exp(-t * g * k))
    a = np.diag([1, np.sqrt(d)])
    b = np.array([[0, np.sqrt(1 - d)], [0, 0]])
    return ((1 - p) * np.eye(4) + p * conj(Z)) @ (conj(a) + conj(b))


def variant(program, zone=False):
    n, K, steps, U = program
    assert n == 3
    r = 0.06 * 0.005
    sites = local_support(K)
    S = conj(K)
    T = local_error(sites, r) @ S
    # flags: no optional controls, control errors, controls plus routing.
    R = np.stack([S, T, T])
    cnt = len(sites)
    xc = 0
    exposure = 0.0
    for moving, active, seg, L in steps:
        if not zone:
            for i in moving:
                R[2] = 0.9999 * R[2] + 0.0001 * conj(ZG[i]) @ R[2]
        if zone and len(active) == 2:
            # Constant three-atom zone. Positive edge: +++ and inversion
            # of the spectator. Negative edge: invert each endpoint in turn.
            t, w, _ = seg[0]
            assert len(seg) == 1
            spectator = next(iter({0, 1, 2} - active))
            flips = [None, spectator] if w is None else sorted(active)
            new = []
            for flip in flips:
                J = XG[flip] if flip is not None else np.eye(8)
                new.append((t / 2, flip, np.diag(J @ np.diag(np.exp(1j * t * A * ALL / 2)) @ J)))
            assert np.max(abs(new[0][2] * new[1][2] - seg[0][2])) < 1e-12
            seg = new
            active = {0, 1, 2}
        for t, w, diag in seg:
            exposure += len(active) * t
            J = XG[w] if w is not None else np.eye(8)
            # Physical presentation X -> positive native evolution -> noise -> X.
            V = J @ np.diag(diag)
            if w is not None:
                R = conj(J) @ R
                R[1:] = local_error((w,), r) @ R[1:]
            F = channel_on_wires([damp(t, 0.5) if i in active else np.eye(4) for i in range(3)])
            R = (F @ conj(V @ J.T)) @ R
            if w is not None:
                R = conj(J) @ R
                R[1:] = local_error((w,), r) @ R[1:]
                xc += 2
        R = conj(L) @ R
        sites = local_support(L)
        cnt += len(sites)
        R[1:] = local_error(sites, r) @ R[1:]
    R = conj(U.conj().T) @ R
    assert abs(R[:, ::9, :].sum(axis=1) - np.eye(8).reshape(64)).max() < 5e-11
    f = (8 + R.trace(axis1=1, axis2=2).real) / 72
    for m in R[1:]:
        C = m.reshape(8, 8, 8, 8).transpose(0, 2, 1, 3).reshape(64, 64)
        assert np.linalg.eigvalsh(C)[0] > -1.0e-10
    return dict(
        avg=f[0], avg_local=f[1], avg_local_move=f[2], single=cnt, xpulses=xc, exposure=exposure
    )
