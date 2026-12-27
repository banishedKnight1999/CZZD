"""Appendix B.2. Direct check of the projection in five spinor charts.

Uses elementary finite-field helpers from certify.py, but evaluates the marker
by its original trace, interpolates in the input coordinate at full degree,
and forms the original 75 by 75 Sylvester determinant. No quotient algebra or
cubic elimination is needed on this verification path. See README.md.
"""
import json
import certify as field
from certify import P, I, add, sub, mul, sc, eye, tr, tp, kron, mod, inv, det, res, interp

if not __debug__:
    raise RuntimeError("This calculation requires assertions.")

VECTORS = [("-i", "-i", "1", "i", "-i", "-i", "i", "-i"),
           ("i", "-1", "-1", "i", "-1", "1", "i", "-1"),
           ("i", "1", "1", "i", "-i", "1", "i", "-i"),
           ("i", "-1", "-i", "-i", "i", "1", "1", "1")]


def anchor(k):
    U = eye(8)
    for text in VECTORS:
        def evaluate(j):
            lookup = {"i": j, "-i": -j, "1": 1, "-1": -1}
            return [lookup[a] for a in text]
        v, bar = evaluate(k), evaluate(-k)
        R = sub(eye(8), sc(inv(4), [[x*y for y in bar] for x in v]))
        U = mod(mul(R, U))
    return U


def pauli(k):
    return ([[0, 1], [1, 0]], [[0, -k], [k, 0]], [[1, 0], [0, -1]])


def basis(k):
    B = pauli(k)
    return [mod(sc(k, mul(kron(B[1], B[1]), kron(eye(2), A)))) for A in B]


def pairing(A, B):
    return sum(x*y for a, b in zip(A, B) for x, y in zip(a, b))


def transfer(V, Vbar):
    S = [kron(A, eye(4)) for A in pauli(I)]
    return [[(tr(mul(Y, mul(mul(V, X), tp(Vbar))))*inv(8)) % P for Y in S] for X in S]


def obs(V, Vbar, x):
    input_pauli = add(*(sc(a, S) for a, S in zip(x, pauli(I))))
    return mod(mul(mul(V, kron(input_pauli, eye(4))), tp(Vbar)))


def compression(O, row, column):
    def block(i, j):
        return [r[4*j:4*j+4] for r in O[4*i:4*i+4]]
    return mod(add(*(sc(row[i]*column[j], block(i, j)) for i in range(2) for j in range(2))))


# Evaluate N_ij = Tr(E_j^dagger X^T E_i X)/4.  Two residue embeddings
# are used, including when the input X is not unitary.
E = basis(I)
Ebar = basis(-I)


def N(X, left, barred):
    out = []
    for A in left:
        triple = mod(mul(tp(X), mul(A, X)))
        out.append([pairing(B, triple)*inv(4) % P for B in barred])
    return out


def marker(X, Xbar):
    A = N(X, E, Ebar)
    B = N(Xbar, Ebar, E)
    gram = sub(mul(A, tp(B)), mul(tp(B), A))
    return det(sc(inv(2), add(gram, tp(gram))))


def quantities(V, Vbar, x, t):
    """B, q, d, P0, P1, Z_* in the unnormalised spinor (1,t)."""
    O = obs(V, Vbar, x)
    H = compression(O, (1, t), (1, t))
    K = compression(O, (-t, 1), (1, t))
    Kdag = compression(O, (1, t), (-t, 1))
    assert tr(H) % P == 0
    B = tr(mul(mul(H, H), H)) % P
    D = mod(mul(Kdag, K))
    s = tr(D)*inv(2) % P
    q = (s*s*inv(2)-tr(mul(D, D))*inv(4)) % P
    d = (s*s-4*q) % P
    A = sub(sc(s, eye(4)), D)
    L0, L0bar = mul(K, A), tp(mul(A, Kdag))
    F = interp([marker(mod(add(L0, sc(r, K))),
                       mod(add(L0bar, sc(r, tp(Kdag))))) for r in range(13)])
    even, odd = (sum(c*pow(q, j, P) for j, c in enumerate(F[k::2])) % P for k in (0, 1))
    return [B, q, d, even, odd, (even*even-q*odd*odd) % P]


def data(V, Vbar, e, axis, t):
    # The chart at t=0 uses (a,b)=(lambda,1); a finite projected node
    # uses (a,b)=(1,c/t). These two charts are tested independently.
    degree = (3, 4, 4, 36, 34, 72)
    times = 1 if t == 0 else inv(t)
    def vector(i):
        return [((i if t == 0 else 1)*x + (1 if t == 0 else i*times)*y) % P
                for x, y in zip(e, axis)]
    table = [quantities(V, Vbar, vector(i), t) for i in range(74)]
    out = []
    for j, deg in enumerate(degree):
        g = interp([row[j] for row in table])
        assert not any(g[deg+1:])
        out.append(g[:deg+1])
    return out


def direction(T, t):
    tau = [(2*t*a+(1-t*t)*b) % P for a, _, b in T]
    return [tau[2], 0, -tau[0] % P]


def check():
    V = mod(sc(192, anchor(I)))
    Vbar = mod(sc(247, anchor(-I)))
    assert mod(mul(V, tp(Vbar))) == eye(8) and det(V) == det(Vbar) == 1
    T = transfer(V, Vbar)
    assert T == field.T
    a, _, c = tp(T)
    e = [(a[(j+1)%3]*c[(j+2)%3] - a[(j+2)%3]*c[(j+1)%3]) % P for j in range(3)]
    axis = direction(T, 0)
    assert e == [481, 731, 881] and axis == [0, 0, 810]
    B, q, d, P0, P1, Z = data(V, Vbar, e, axis, 0)
    direct = res(B, Z)
    reflected = res(B[::-1], Z[::-1])
    assert reflected == direct  # Reversing a,b costs (-1)**(3*72).
    head = quantities(V, Vbar, e, 0)
    _, rem = field.divide(Z, B)
    assert B == [676, 956, 979, 349] and head[0] == B[-1] and head[5] == Z[-1] == 921
    assert rem == [924, 465, 968] and res(B, rem) == 247
    assert direct == pow(B[-1], 70, P)*res(B, rem) % P == field.at()[0] == 649
    result = {"transfer": T, "e": e, "h10": axis, "B": B, "Z": Z,
              "Z_mod_B": rem, "small_resultant": res(B, rem),
              "original_75_by_75": direct, "reverse_chart_75_by_75": reflected, "scaled_nodes": []}
    for t in [1, 2, 5, 14]:
        z = (t-inv(t)) % P
        w = (t+inv(t)) % P
        assert w
        raw = data(V, Vbar, e, direction(T, t), t)
        scale = [t**3, t**4, t**4, t**36*w**3, t**34*w**3, t**72*w**6]
        b, q, d, p0, p1, zz = [[x*inv(k) % P for x in g] for g, k in zip(raw, scale)]
        assert b[-1] != 0
        f = [(v*inv(t))%P for v in direction(T, t)]
        xx = [sum(y*y for y in e)%P, 2*sum(y*u for y, u in zip(e, f))%P,
              sum(u*u for u in f)%P]
        row = [res(b, zz), res(b, q), res(b, d), res(b, xx), b[0], b[3],
               res(b, field.dx(b)), res(b, p1), res(b, p0)]
        reduced = field.at(z)
        reduced[7] = reduced[7]*pow(b[3], 34, P) % P
        reduced[8] = reduced[8]*pow(b[3], 36, P) % P
        assert row == reduced
        result["scaled_nodes"].append({"t": t, "z": z, "nine_values": row})
    return result


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))

