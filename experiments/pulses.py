"""Map each decoded CZZD gate to the local and ZZ pulse layers."""

import math

import checker as c
import models as M
import numpy as np
import wire


def pulses(bits):
    blob = wire.decode(bits)
    angles = np.zeros((8, 3))
    L = np.tile(np.eye(8, dtype=complex), (9, 1, 1))
    rows = np.arange(8)
    for j, m, k, v, d, _ in c.factors(*c.read_frame(blob)):
        if not v:
            assert (j, m) == (6, 6)
            angles[5, 0] = np.pi / 4
        elif len(v) == 2:
            angles[j - 1, (6, 5, 3).index(m)] = math.atan2(v[1], v[0])
        else:
            a, x, y, z = (u / d for u in v)
            if k == 3:
                a, z = (a + z) / np.sqrt(2), (z - a) / np.sqrt(2)
            mat = np.array([[complex(a, z), complex(y, x)], [complex(-y, x), complex(a, -z)]])
            idx = ((rows & m) != 0).astype(int)
            Q = mat[idx[:, None], idx]
            Q *= ((rows[:, None] ^ rows) & ~m) == 0
            L[j] = Q @ L[j]
    W = M.circuit(angles, L, 1)
    cols, d = c.reconstruct(c.decode(blob))
    T = np.array([[complex(a / d, b / d) for a, b in col] for col in cols]).T
    assert M.opnorm(W - T) < 4e-14
    assert angles[5, 0] == np.pi / 4 and angles[2, 1] == angles[6, 0] == 0
    return angles, L, 1
