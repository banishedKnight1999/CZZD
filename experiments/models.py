"""Three-qubit channels in the Pauli basis, including the calibration sweep."""

from itertools import product

import numpy as np

P2 = (
    np.array(
        [0, 2, 5, 8, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100]
    )
    / 1e4
)
DELTA = 1 - np.sqrt(1 - 1.25 * P2)
RATES = DELTA / (1 + np.sqrt(1 - 4 * DELTA / 3))
REF = int(np.flatnonzero(P2 == 0.005)[0])
A = np.pi / 4
I8 = np.eye(8)
I64 = np.eye(64)
EDGES = ((0, 1), (0, 2), (1, 2))
WORDS = np.array(list(product(range(4), repeat=3)))
P = np.array([np.eye(2), [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], np.diag([1, -1])], complex)


def word(w):
    return np.kron(np.kron(P[w[0]], P[w[1]]), P[w[2]])


BASIS = np.array([word(w).flatten(order="F") for w in WORDS]).T / np.sqrt(8)
BD = BASIS.conj().T.copy()
WIRES = np.array(
    [[word([i if q == j else 0 for q in range(3)]) for i in range(4)] for j in range(3)]
)
ZZ = np.array([WIRES[x, 3] @ WIRES[y, 3] for x, y in EDGES])
IMG = np.diagonal(ZZ, axis1=1, axis2=2).T.real
ECHO = np.array([[1, 1, 1], [-1, -1, 1], [-1, 1, -1], [1, -1, -1]], float)
SHIFT = np.array(list(product([0, 1, -1], repeat=3)))


def ideal(U):
    T = BD @ np.kron(U.conj(), U) @ BASIS
    assert np.max(abs(T.imag)) < 1e-11
    return T.real.copy()


def opnorm(A):
    return float(np.linalg.norm(A, 2))


def fold(th, L):
    k = np.rint(th / (2 * A)).astype(int)
    t = th - 2 * A * k
    assert abs(t).max() <= A + 1e-13
    K = L.copy()
    K[1:] *= ((1j) ** ((k @ IMG.T).astype(int) % 4))[:, None, :]
    return t, K


def circuit(t, L, ph):
    W = L[0]
    for j, v in enumerate(t):
        W = L[j + 1] @ (np.exp(1j * IMG @ v)[:, None] * W)
    return ph * W


def rates(t):
    M = np.zeros((len(t), 3, 3))
    for j, (x, y) in enumerate(EDGES):
        M[:, x, y] = M[:, y, x] = abs(t[:, j]) / 2
    N = abs(np.linalg.eigvalsh(M)).sum(axis=1)
    w = M.sum(axis=2)
    denom = w.sum(axis=1, keepdims=True)
    q = N[:, None] * w / np.where(denom > 0, denom, 1)
    r = RATES[:, None, None]
    s = 2 * r * q / (2 * r * q + A * (1 - r))
    z = r * (w > 0)
    return N, s, z


def evolve(t, L, U, s, z):
    # Columns propagate all 64 normalized Pauli basis elements.
    S = np.broadcast_to(ideal(L[0]), (len(P2), 64, 64)).copy()
    for j, v in enumerate(t):
        f = (1 - 4 * s[:, j, None, :] / 3 * (WORDS != 0)).prod(axis=-1)
        g = (1 - 2 * z[:, j, None, :] * ((WORDS == 1) | (WORDS == 2))).prod(axis=-1)
        S *= (f * g)[:, :, None]
        S = ideal(L[j + 1] * np.exp(1j * IMG @ v)[None, :]) @ S
    S = ideal(U.conj().T) @ S
    assert np.max(abs(S[:, 0, :] - I64[0])) < 1e-10
    assert np.max(abs(S[:, :, 0] - I64[0])) < 1e-10
    return S


def check_local(L):
    # Locality by ranks across every single-wire bipartition in operator space.
    a = L.reshape(-1, 2, 2, 2, 2, 2, 2).transpose(0, 1, 4, 2, 5, 3, 6).reshape(-1, 4, 4, 4)
    for j in range(1, 4):
        sv = np.linalg.svd(np.moveaxis(a, j, 1).reshape(-1, 4, 16), compute_uv=False)
        assert sv[:, 1].max() < 1e-10
    assert np.max(abs(L @ L.conj().transpose(0, 2, 1) - I8)) < 1e-10


def check_calibration():
    _, s, z = rates(np.array([[A, 0.0, 0.0]]))
    assert np.max(abs(s - z)) < 1.0e-14
    tr1 = 1 + 2 * (1 - 4 * RATES / 3) * (1 - 2 * RATES) + (1 - 4 * RATES / 3)
    id1 = (1 - RATES) ** 2 + RATES**2 / 3
    err = float(max(abs(1 - (4 + tr1**2) / 20 - P2).max(), abs(0.8 * (1 - id1**2) - P2).max()))
    assert err < 1e-13
    return err


EPS = 1.0e-13
SWITCH = 1.0e-4


def calibration(p, k):
    # Solve using dimensionless rates Gamma*t0 over t0 = a/J.
    if p == 0:
        return 0.0, 0.0
    left, right = 0.0, 1.0
    for _ in range(64):
        g = (left + right) / 2
        if 2 * np.exp(-(0.5 + k) * g) + np.exp(-g) > np.sqrt(16 - 20 * p) - 1:
            left = g
        else:
            right = g
    g = (left + right) / 2
    return g, k * g


def p_calibrated(g, h):
    return 1 - (4 + (1 + 2 * np.exp(-g / 2 - h) + np.exp(-g)) ** 2) / 20


G0, H0 = calibration(0.005, 0.5)
CONFIG = [calibration(p, 0.5) for p in P2] + [
    calibration(0.005, 0),
    calibration(0.005, 2),
    (0.0, 0.0),
    (G0, 0.0),
    (0.0, H0),
    (G0, H0),
]
G, H = np.array(CONFIG).T
B = len(G)
K0, K2, OFF, RELAX, DEPHASE, SHUTTLE = range(len(P2), B)
assert P2[REF] == 0.005 and P2[0] == 0
calerr = float(np.max(abs(p_calibrated(G[: K2 + 1], H[: K2 + 1]) - np.r_[P2, 0.005, 0.005])))
assert calerr < 1e-14
XMAT = [WIRES[k, 1] for k in range(3)] + [I8]
XY = [np.where((WORDS[:, k] == 1) | (WORDS[:, k] == 2))[0] for k in range(3)]
ZROW = [np.where(WORDS[:, k] == 3)[0] for k in range(3)]
IROW = [np.where(WORDS[:, k] == 0)[0] for k in range(3)]
XPTM = np.array([np.where(WORDS[:, k] >= 2, -1.0, 1.0) for k in range(3)] + [np.ones(64)])


def schedule(t):
    """Input in radians. Output intervals in units of pi/(4J)."""
    q = t / A
    nz = np.flatnonzero(t != 0)
    if not len(nz):
        return (), [], np.zeros(3, dtype=int)
    if len(nz) == 1:
        j = nz[0]
        active = EDGES[j]
        flip = active[0] if q[j] < 0 else -1
        return active, [(flip, abs(q[j]))], np.zeros(3, dtype=int)
    dots = (q + 2 * SHIFT) @ ECHO.T
    total = -np.min(dots, axis=1)
    i = np.flatnonzero(total <= total.min() + EPS)[0]
    times = (dots[i] + total[i]) / 4
    assert min(times) > -EPS and np.max(abs(times @ ECHO - q - 2 * SHIFT[i])) < EPS
    return (0, 1, 2), [(k - 1, d) for k, d in enumerate(times) if d > EPS], SHIFT[i]


def decay(S, dt, active):
    d = np.exp(-G * dt)[:, None, None]
    c = np.exp(-(0.5 * G + H) * dt)[:, None, None]
    for k in active:
        S[:, XY[k]] *= c
        S[:, ZROW[k]] = d * S[:, ZROW[k]] + (1 - d) * S[:, IROW[k]]


def neutral(U, scheme, th, K, phi):
    check_local(K)
    W = circuit(th, K, phi)
    err = opnorm(W - U)
    assert err < (0.263 * 2**-27 if scheme == "czzd" else 1.0e-10)
    t, L = fold(th, K)
    S = np.broadcast_to(ideal(L[0]), (B, 64, 64)).copy()
    W2 = L[0]
    duration = exposure = 0.0
    switches = 0
    previous = None
    for j, row in enumerate(t):
        active, seq, shift = schedule(row)
        if scheme != "czzd":
            assert len(active) == 2 and len(seq) == 1 and abs(seq[0][1] - 1.0) < EPS
            if previous is not None and previous != active:
                moves = set(previous) ^ set(active)
                assert len(moves) == 2
                switches += 1
                for k in sorted(moves):
                    S[SHUTTLE, XY[k]] *= 1 - 2 * SWITCH
            previous = active
        # Edge shifts of +pi/2 leave local Pauli products to invert after the layer.
        extra = (-1j) ** ((IMG @ shift).astype(int) % 4)
        after = L[j + 1] * extra[None, :]
        if seq:
            edges = [u in active and v in active for u, v in EDGES]
            generator = IMG @ np.asarray(edges, float)
        for h, (flip, dt) in enumerate(seq):
            duration += dt
            exposure += len(active) * dt
            # First ideal X, then all positive ZZ, then lab-frame damping,
            # then the restoring X.  flip=-1 indexes the identity.
            V = np.exp(1j * A * dt * generator)[:, None] * XMAT[flip]
            S = ideal(V) @ S
            decay(S, dt, active)
            if flip != -1:
                S *= XPTM[flip][None, :, None]
            W2 = XMAT[flip] @ V @ W2
        W2 = after @ W2
        S = ideal(after) @ S
    W2 *= phi
    schedule_err = opnorm(W2 - W)
    assert schedule_err < 2e-12
    S = ideal(U.conj().T) @ S
    tp_err = float(np.max(abs(S[:, 0] - I64[0])))
    zero_err = float(np.max(abs(S[0] - ideal(U.conj().T @ W))))
    assert max(tp_err, zero_err) < 1e-10
    assert np.max(abs(S[OFF] - S[0])) < 1e-12
    assert np.max(abs(S[DEPHASE, :, 0] - I64[:, 0])) < 1e-10
    proc = S.trace(axis1=1, axis2=2) / 64
    avg = (8 * proc + 1) / 9
    assert abs(avg[0] - 1) < 1e-10 and np.all(np.diff(avg[: len(P2)]) < 0)
    assert avg[REF] < min(avg[RELAX], avg[DEPHASE]) and avg[SHUTTLE] <= avg[REF] + 1e-11
    if scheme == "czzd":
        assert switches == 0 and abs(avg[SHUTTLE] - avg[REF]) < 1e-12
    return avg, exposure, S[REF]
