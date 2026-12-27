"""Read-only checks of all saved ideal schedules and integer QIS63 packets.

Requires Python 3.10+, NumPy, and the local unmodified R4 codec63.py.
"""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path

import numpy as np
import codec63 as codec

HERE = Path(__file__).resolve().parent
P = 42
SCHEMES = dict(czzd48=48, gray56=56, kak76=76, merge94=94, zxz95=95)
EDGES = np.array(list(combinations(range(4), 2)))
Z = np.array(list(product([1, -1], repeat=4)))
ZZ = Z[:, EDGES[:, 0]] * Z[:, EDGES[:, 1]]


def norm(A):
    return float(np.linalg.norm(A, 2))


def input_radius(target):
    """Exact defect bounds for a nearby SU(8) reference (see README)."""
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
    det_defect = sq(codec._add(minors[-1], (-d ** 8, 0)))
    assert defect << (2 * (P + 39)) < d ** 4
    assert det_defect << (2 * (P + 39)) < d ** 16


def check_packet(path):
    rec = json.loads(path.read_text())
    blob = bytes.fromhex(rec['packet'])
    input_radius(rec['target'])
    cert = codec.verify(blob, rec['target'], Fraction(1, 2 ** P), Fraction(1, 2 ** (P + 37)))
    assert rec['p'] == P and rec['evidence']['strict']
    assert all(rec['evidence']['report'][k] == v for k, v in cert.items())
    b = Fraction(cert['bound']) * 2 ** P
    assert b < Fraction(294, 1000)
    cols, den = codec.reconstruct(codec.decode(blob))
    codec._su8(cols, den)
    M = np.array([[complex(x / den, y / den) for x, y in row] for row in zip(*cols)])
    return M, float(b)


def check_embedded_leaves(scheme, K, theta, matrices):
    # Trailing local Z factors of each parity flip are stored in the next K.
    # Undo them on the input of the corresponding three-wire subcircuit.
    if scheme == 'czzd48':
        windows = [(0, 0, []), (13, 1, [1]), (27, 2, [2, 3]), (40, 3, [])]
    elif scheme == 'gray56':
        windows = [(0, 0, []), (16, 4, [1]), (32, 5, [1]), (48, 3, [1])]
    else:
        return []
    residuals = []
    for start, idx, qs in windows:
        assert np.all(theta[start:start + 8, :3] == 0)
        W = np.diag(np.exp(.25j * np.pi * Z[:8, qs].sum(axis=1)))
        for j, (a, b, c) in enumerate(K[start:start + 9, 1:]):
            if j:
                W = np.exp(1j * ZZ[:8] @ theta[start + j - 1])[:, None] * W
            W = np.kron(a, np.kron(b, c)) @ W
        residuals.append(norm(W - matrices[idx]))
    assert max(residuals) < 1e-12
    return residuals


def replay(K, theta, phase):
    W = np.eye(16, dtype=complex)
    for j, row in enumerate(K):
        if j:
            W *= np.exp(1j * (ZZ @ theta[j - 1]))[:, None]
        W = np.einsum('ai,bj,ck,dl,ijklm->abcdm', *row,
                      W.reshape(2, 2, 2, 2, 16), optimize=True).reshape(16, 16)
    return phase * W


def main():
    leaves = HERE / 'leaves'
    circuits = HERE / 'circuits'
    assert len(list(leaves.glob('*.json'))) == 78
    assert len(list(circuits.glob('*.npz'))) == 65
    bound, windows, errors = [], [], {s: [] for s in SCHEMES}
    for i in range(13):
        matrices = []
        for j in range(6):
            M, b = check_packet(leaves / f'{i}_{j}.json')
            matrices.append(M)
            bound.append(b)
        target = None
        for scheme, L in SCHEMES.items():
            with np.load(circuits / f'{i}_{scheme}.npz', allow_pickle=False) as f:
                K, theta, ph, U = [f[k] for k in ('K', 'theta', 'phase', 'target')]
            assert K.shape == (L + 1, 4, 2, 2) and theta.shape == (L, 6) and np.isrealobj(theta)
            assert U.shape == (16, 16) and ph.shape == () and abs(abs(ph) - 1) < 1e-12
            assert np.max(abs(K.conj().swapaxes(-1, -2) @ K - np.eye(2))) < 1e-12
            assert np.max(abs(np.linalg.det(K) - 1)) < 1e-12
            assert norm(U.conj().T @ U - np.eye(16)) < 1e-12 and abs(np.linalg.det(U) - 1) < 1e-12
            assert target is None or np.array_equal(U, target)
            target = U
            assert np.isfinite(theta).all()
            assert all(np.unique(EDGES[row != 0]).size <= 3 for row in theta)
            W = replay(K, theta, ph)
            err = norm(W - U)
            assert err < 1e-10 and norm(W.conj().T @ W - np.eye(16)) < 1e-11
            errors[scheme].append(err)
            windows.extend(check_embedded_leaves(scheme, K, theta, matrices))
    print(json.dumps(dict(
        targets=13, schedules=sum(map(len, errors.values())),
        checked_integer_packets=len(bound), p=P, max_bound_in_eta=max(bound),
        checked_leaf_windows=len(windows), max_leaf_window_error=max(windows),
        max_replay_op_error={s: max(v) for s, v in errors.items()}), indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
