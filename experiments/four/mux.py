"""Select the shortest echo for the three multiplexed rotations in 48 calls."""

import assemble as m
import numpy as np

A = m.PI4
# At each mask use the local coefficient and, if present, both listed neighbors.
# The outer rotations must finish at mask 3. Closing the middle rotation
# returns to 0. Its three options permute the original control bits.
base = ((0, (1, 2)), (4, ()), (7, (5, 6)), (3, ()))
ends = (
    base,
    ((0, (2, 4)), (1, ()), (7, (5, 6)), (3, ())),
    ((0, (1, 4)), (2, ()), (7, (5, 6)), (3, ())),
    ((0, ()), (4, (5, 6)), (1, ()), (3, (2, 7))),
    ((0, ()), (4, (5, 6)), (2, ()), (3, (1, 7))),
)
middle = (
    base,
    ((0, (2, 4)), (1, ()), (7, (3, 5)), (6, ())),
    ((0, (1, 4)), (2, ()), (7, (3, 6)), (5, ())),
)
walsh = np.array([[(-1) ** ((a & b).bit_count()) for a in range(8)] for b in range(8)]) / 8


def controls(mask):
    return [3 - i for i in range(3) if mask & (1 << i)]


def verify(path, closed):
    assert path[0][0] == 0 and (closed or path[-1][0] == 3)
    assert sorted([v for mask, nb in path for v in (mask, *nb)]) == list(range(8))
    assert all(len(nb) in (0, 2) and all((j ^ k).bit_count() == 1 for k in nb) for j, nb in path)
    a = [p for p, b in path]
    moves = [u ^ v for u, v in zip(a, a[1:] + ([0] if closed else []))]
    assert [m.bit_count() for m in moves] == ([1, 2, 1, 2] if closed else [1, 2, 1])
    if closed:
        assert moves[1] == moves[3]


for path in ends:
    verify(path, False)
for path in middle:
    verify(path, True)


def fold(x):
    return x - 2 * A * np.rint(x / (2 * A))


def choices(path, beta, closed):
    # A two-control flip and a paired rotation can share the same
    # control-control edge. Add opposite angles on this edge. The control
    # bits are never mixed by the mux, so the two extra factors cancel.
    group = path[1][0] ^ path[2][0]
    assert group.bit_count() == 2
    delta = {}
    time = 0.0
    for a, nb in path:
        if not nb:
            continue
        i, k = nb
        x, y = fold(beta[i]), fold(beta[k])
        # The third edge is used only for the same pair of controls.
        if i ^ k == group:
            z = np.sign(x * y) * min(abs(x), abs(y))
            delta[a] = z
            time += max(abs(x), abs(y))
        else:
            time += abs(x) + abs(y)
    total = sum(delta.values())
    if closed:
        # The two flips take angles A and A-total, leaving 2*A in all.
        extra = (A, A - total)
    else:
        extra = (-total,)
    time += sum(2 * A - abs(fold(x)) for x in extra)
    return time, delta, extra, tuple(sorted(controls(group)))


class Circuit(m.Schedule):
    def mux(self, angles, side):
        closed = side == "closed"
        candidates = middle if closed else ends
        beta = walsh @ angles
        route = min(candidates, key=lambda r: choices(r, beta, closed)[0])
        _, delta, extra, pair = choices(route, beta, closed)
        ops = []
        double = 0
        for j, (a, nb) in enumerate(route):
            ops.append((self.loc, (0, m.rz(beta[a])), 0.0))
            if nb:
                ops.append(
                    (
                        self.add,
                        ({(0, 4 - (a ^ b).bit_length()): beta[b] for b in nb},),
                        delta.get(a, 0.0),
                    )
                )
            if j < 3 or closed:
                bits = controls(a ^ route[(j + 1) % len(route)][0])
                angle = 0.0
                if len(bits) == 2:
                    angle = extra[double]
                    double += 1
                    assert tuple(sorted(bits)) == pair
                ops.append((self.flips, (0, bits), angle))
        assert double == len(extra)
        for fn, args, z in reversed(ops) if side == "left" else ops:
            fn(*args)
            if z != 0:
                # This link is inside the same triple and needs no new call.
                h = m.EDGES.index(pair)
                assert self.theta[-1][h] == 0
                self.theta[-1][h] = z
        if closed:
            # The three or four extra rotations sum to pi/2.
            # i(iZ) tensor (iZ) = -i ZZ so the residual phase cancels.
            for q in pair:
                self.loc(q, 1j * m.Z)
            self.phase *= 1j
