"""Compile structured operations into the eight slots of Figure 1.

Indices below are the *roles* on the three wires, starting at zero.
Construction is independent of the noise rates.
"""

from functools import reduce

import checker
import numpy as np
import wire

A = np.pi / 4
D = A / 2
I, X, Y, Z = np.array([np.eye(2), [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], np.diag([1, -1])], complex)
H = (X + Z) / np.sqrt(2)
G = (I - 1j * X - 1j * Y + 1j * Z) / 2


def adj(q):
    return q.conj().T


def rot(p, a):
    return np.cos(a) * I + 1j * np.sin(a) * p


def rx(a):
    return rot(X, a)


def ry(a):
    return rot(Y, a)


def rz(a):
    return rot(Z, a)


def kron(*a):
    return reduce(np.kron, a)


def norm(q):
    return float(np.linalg.norm(q, 2))


def quat(w, x, y, z):
    return w * I + 1j * (x * X + y * Y + z * Z)


def coords(q):
    a, b = q[0]
    return np.array([a.real, b.imag, b.real, a.imag])


def prod(theta, loc):
    w = kron(*loc[0])
    for (a, b, c), l in zip(theta, loc[1:]):
        p = a * kron(Z, Z, I) + b * kron(Z, I, Z) + c * kron(I, Z, Z)
        w = kron(*l) @ (np.exp(1j * np.diag(p))[:, None] * w)
    return w


def img(role):
    # Original computational-basis indices in the wire order of Figure 1.
    return np.arange(8).reshape(2, 2, 2).transpose(role).ravel()


def assign(U, role):
    a = img(role)
    return U[np.ix_(a, a)]


def grid(R, role):
    a = img(role)
    return {
        k: np.asarray(v, dtype=object)[np.ix_(a, a)].tolist()
        if k in ("real_numerators", "imag_numerators")
        else v
        for k, v in R.items()
    }


class Design:
    def __init__(self, role=(0, 1, 2)):
        self.role = role
        self.K = np.broadcast_to(I, (9, 3, 2, 2)).copy()
        self.th = np.zeros((8, 3))
        self.K[3, 0] = self.K[5, 0] = G
        self.K[0, 0] = adj(G @ G)
        self.end(0, 0)

    def end(self, a, b):
        self.a = a
        self.b = b
        self.K[8, 0] = ry(a) @ rz(b)

    def loc(self, j, i, Q):
        self.K[j, i] = Q @ self.K[j, i]

    def layer(self, j, a, b, c):
        assert np.all(self.th[j - 1] == 0)
        self.th[j - 1] = [a, b, c]

    def axes(self, j, a, b, c, f2=I, f3=I):
        # On roles 2 and 3, a ZZ pulse becomes (F Z F*) on either wire.
        self.layer(j, a, b, c)
        for i, f in [(1, f2), (2, f3)]:
            self.loc(j - 1, i, adj(f))
            self.loc(j, i, f)

    def standard(self):
        t = self.th.copy()
        l = self.K.copy()
        assert (t[2, 1], t[5, 0], t[6, 0]) == (0, A, 0)
        for i, n in ((1, 8), (2, 5)):
            # Move a Z rotation to the next local gate on the same wire.
            for j in range(n):
                a = l[j, i, 0, 0]
                z = np.angle(a) if abs(a) > 1.0e-12 else 0.0
                l[j, i] = rz(-z) @ l[j, i]
                l[j + 1, i] = l[j + 1, i] @ rz(z)
        assert max(norm(q @ adj(q) - I) for row in l for q in row) < 1.0e-12
        assert max(abs(np.linalg.det(q) - 1) for row in l for q in row) < 1.0e-12
        assert norm(prod(t, l) - prod(t, self.K)) < 1.0e-12
        return t, l

    def encode(self, U, R, p=27):
        t, l = self.standard()
        wanted = assign(U, self.role)
        W = prod(t, l)
        sg = 1 if np.vdot(wanted, W).real > 0 else -1
        err = norm(sg * W - wanted)
        assert err < 1.0e-12, (err, np.vdot(wanted, W) / 8)
        fields = [None] * 63
        n = (1 << (p + 8)) - 1
        for j, mask, k, typ in checker.schedule():
            if typ in ("G", "C"):
                continue
            if typ in ("P", "Z") or k == 4:
                a = self.a if k == 4 else self.b + A if k == 3 else t[j - 1, (6, 5, 3).index(mask)]
                vec = np.array([np.cos(a), np.sin(a)])
            else:
                v = coords(l[j, (4, 2, 1).index(mask)])
                vec = v[{"XYZ": [0, 1, 2, 3], "XY": [0, 1, 2], "Y": [0, 2]}[typ]]
                assert (
                    norm(l[j, (4, 2, 1).index(mask)] - quat(*checker.pad(list(vec), typ))) < 1.0e-12
                )
            if vec[0] < -1.0e-13:
                vec = -vec
                sg = -sg
            for ix, v in enumerate(vec[1:]):
                fields[k + ix] = int(np.rint(np.clip(v / (1 + vec[0]), -1, 1) * n))
        word = wire.encode(checker.pack(p, sg, fields))
        st = wire.check(word, grid(R, self.role), p)
        return word, st, err


def toffoli():
    s = Design()
    s.end(0, -D)
    s.loc(0, 2, 1j * H)
    s.layer(1, 0, 0, D)
    s.loc(1, 1, rz(-D))
    s.loc(1, 2, rz(-D))
    s.loc(5, 1, 1j * H)
    s.layer(6, A, 0, 0)
    s.loc(6, 1, rz(D) @ (-1j * H) @ rz(-A))
    s.layer(7, 0, D, -D)
    s.loc(7, 1, 1j * H)
    s.layer(8, -A, 0, 0)
    s.loc(8, 1, (-1j * H) @ rz(A))
    s.loc(8, 2, -1j * H)
    return s


def fredkin():
    s = Design()
    s.end(0, -D)
    # The branch on |0> is undone by two rotations on the last two wires.
    c, h = np.cos(D), np.sin(D)
    p = quat(-0.5, -0.5, -0.5, 0.5)
    l2 = quat(h / 2, c / 2, -c / 2, h / 2 - c)
    l3 = quat(0.5, 0, -0.5, 1 / np.sqrt(2))
    r2 = rx(D)
    r3 = quat(-c, h, -c, h) / np.sqrt(2)
    s.loc(0, 1, r2)
    s.loc(0, 2, r3)
    s.axes(1, 0, 0, -A, ry(-A), ry(-A))
    s.axes(2, 0, 0, D, rx(A), rx(A))
    s.loc(2, 1, l2 @ (1j * X))
    s.loc(2, 2, l3 @ (1j * X))
    s.axes(6, A, D, D, rx(D), ry(D))
    s.axes(7, 0, 0, A, ry(-A), ry(-D))
    s.axes(8, A, A, A)
    s.loc(8, 1, adj(p))
    return s


def fourier():
    # The output swap is part of the circuit. Roles 1 and 2 are the endpoint bits.
    s = Design((0, 2, 1))
    b = D / 2
    s.K[0, 0] = rz(A - D - b) @ (1j * H)
    s.loc(0, 1, rz(-b))
    s.loc(0, 2, rz(-D))
    s.layer(1, b, D, 0)
    s.loc(1, 2, rz(-D) @ (1j * H))
    s.loc(1, 1, rz(-D))
    s.layer(2, 0, 0, D)
    s.loc(2, 1, rz(A) @ (1j * H))
    # Reverse the sign of the first SWAP angle to retain the SU(8) phase.
    s.loc(0, 0, 1j * Z)
    s.loc(2, 1, 1j * Z)
    s.layer(3, -A, 0, 0)
    for j in (4, 6):
        s.layer(j, A, 0, 0)
    for j in (3, 5):
        s.loc(j, 1, G)
    s.end(3 * A, 0)
    s.loc(8, 1, ry(3 * A))
    return s


def trotter(t=0.2):
    # XX, YY, ZZ commute on one pair. Do not commute rotations on different pairs.
    s = Design((2, 1, 0))
    s.axes(1, 0, 0, -t, rx(A), rx(A))
    s.axes(2, 0, 0, -t)
    s.axes(3, t, 0, -t, ry(-A), ry(-A))
    s.axes(4, t, 0, 0, rx(A))
    s.axes(6, A, 0, 0, 1j * X)
    s.axes(8, t - A, 0, 0, 1j * X)
    return s


SPECS = {500: toffoli, 501: fredkin, 502: fourier, 503: trotter}
