"""Single-qubit layers and commuting ZZ rotations on four wires."""

from fractions import Fraction
from functools import reduce
from itertools import combinations

import checker
import numpy as np
from wire import decode as decode_bits

P = 42
I = np.eye(2, dtype=complex)
X = np.array([[0.0, 1.0], [1.0, 0.0]], complex)
Y = 1j * np.array([[0.0, -1.0], [1.0, 0.0]])
Z = np.diag([1.0, -1.0]).astype(complex)
H = (X + Z) / np.sqrt(2)


def kron(*a):
    return reduce(np.kron, a)


EDGES = tuple(combinations(range(4), 2))
SIGNS = np.array(
    [[(-1) ** ((i & ((8 >> u) | (8 >> v))).bit_count()) for i in range(16)] for u, v in EDGES]
)
PI4 = np.pi / 4


def rz(x):
    return np.diag(np.exp(1j * x * np.array([1, -1])))


def norm(A):
    return float(np.linalg.norm(A, 2))


def replay(K, theta, phase):
    W = kron(*K[0])
    for layer, row in zip(theta, K[1:]):
        W = kron(*row) @ (np.exp(1j * layer @ SIGNS)[:, None] * W)
    return phase * W


class Schedule:
    def __init__(self):
        self.phase = 1.0 + 0j
        self.K = [np.stack([I] * 4)]
        self.theta = []

    def loc(self, wire, op):
        self.K[-1][wire] = op @ self.K[-1][wire]

    def add(self, edges):
        row = np.zeros(6)
        for pair, angle in edges.items():
            row[EDGES.index(tuple(sorted(pair)))] = angle
        self.theta.append(row)
        self.K.append(np.stack([I] * 4))

    def leaf(self, rec, A):
        blob = decode_bits(rec["packet"])
        cert = checker.verify(blob, rec["target"], Fraction(1, 1 << P), Fraction(1, 1 << (P + 37)))
        assert Fraction(cert["bound"]) * (1 << P) < Fraction(263, 1000)
        cols, d = checker.reconstruct(checker.decode(blob))
        checker._su8(cols, d)
        M = np.array([[x / d + 1j * (y / d) for x, y in row] for row in zip(*cols)])
        ph = complex(*rec["phase"])
        assert norm(ph * M - A) < 1e-12
        self.phase *= ph
        p, sg, t = checker.read_frame(blob)
        assert p == P
        for j in range(9):
            edges = {}
            ops = []
            for level, mask, _, nums, den, _ in checker.factors(p, sg, t):
                if level != j:
                    continue
                wire = [q for q in (1, 2, 3) if (8 >> q) & mask]
                if not nums:
                    assert j == 6 and mask == 6
                    edges[tuple(wire)] = PI4
                    ops.append((1, rz(-PI4)))
                elif len(nums) == 2:
                    edges[tuple(wire)] = np.arctan2(nums[1] / den, nums[0] / den)
                else:
                    w, x, y, z = (a / den for a in nums)
                    ops.append((wire[0], w * I + 1j * (x * X + y * Y + z * Z)))
            if j:
                self.add(edges)
            for q, R in ops:
                self.loc(q, R)

    def flips(self, t, controls):
        self.loc(t, H)
        self.add({(q, t): PI4 for q in controls})
        self.loc(t, rz(-len(controls) * PI4))
        for q in controls:
            self.loc(q, rz(-PI4))
        self.phase *= np.exp(1j * len(controls) * PI4)
        self.loc(t, H)

    def mux(self, angles, side, gray=False):
        n = len(angles)
        t = {4: 1, 8: 0}[n]
        route = (
            [(g ^ (g >> 1), []) for g in range(n)]
            if gray
            else [(0, [1, 2]), (4, []), (7, [5, 6]), (3, [])]
            if n == 8
            else [(0, [1, 2]), (3, [])]
        )
        beta = (
            np.array([[(-1) ** ((a & b).bit_count()) for a in range(n)] for b in range(n)])
            @ angles
            / n
        )
        ops = []
        for j, (a, partners) in enumerate(route):
            ops.append((self.loc, (t, rz(beta[a]))))
            if partners:
                ops.append(
                    (self.add, ({(t, 4 - (a ^ b).bit_length()): beta[b] for b in partners},))
                )
            if (j + 1) < len(route) or side == "closed":
                flips = a ^ route[(j + 1) % len(route)][0]
                ops.append((self.flips, (t, [3 - i for i in range(3) if flips & (1 << i)])))
        # X_c D on right, D X_c on left. Each primitive is symmetric.
        for f, args in reversed(ops) if side == "left" else ops:
            f(*args)

    def export(self):
        K = np.stack(self.K)
        phase = self.phase
        for row in K:
            for U in row:
                v = np.exp(0.5j * np.angle(np.linalg.det(U)))
                phase *= v
                U /= v
        return dict(K=K, theta=np.array(self.theta), phase=phase)
