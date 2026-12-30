#pragma once
#include "linear.hpp"
namespace gate {
struct Factorization {
    U ux, uy;
    array<A, 4> Qs;
    array<C, 4> phases;
    C z0, z1;
    A TL, TR;
};
struct Word {
    // Matrix order is from K8 to K0. The arrays themselves use circuit order.
    array<array<U, 3>, 9> K;
    array<array<C, 3>, 8> B;
    int layer = 8;
    Word() {
        for (auto &row : K)
            for (auto &x : row)
                x = U::id();
    }
    void local(const U &a, const U &b, const U &c) {
        auto &k = K[layer];
        k[0] = k[0] * a;
        k[1] = k[1] * b;
        k[2] = k[2] * c;
    }
    void tri(const V &x, const V &y, const C &z12, const C &z13, const C &z23) {
        if (layer <= 0)
            throw runtime_error("too many triangles");
        auto a = basis(x), b = basis(y);
        local(U::id(), a, b);
        B[--layer] = {z12, z13, z23};
        local(U::id(), a.dag(), b.dag());
    }
    void finish() {
        if (layer != 0)
            throw runtime_error("too few triangles");
        U g = mat(Q{1, -1, -1, 1} / R(2));
        K[8][0] = K[8][0] * (K[5][0] * g.dag());
        K[0][0] = (g.dag() * K[3][0]) * K[0][0];
    }
};
static A relative(const A &K, const C &phase) {
    A D = K.dag() * K;
    R s = D.tr().a / 2;
    R r = root(sq(s) / 2 - (D * D).tr().a / 4);
    A U0 = (K * (A::id() * (s + r) - D)) * (R(1) / (r * root(s + r * 2)));
    C z = half(half(U0.det()));
    // Exact fourth-root ambiguity. Pick the same scalar as in the linked CSD.
    auto t = phase * z;
    C a;
    if (t.a.sgn() && (-t.a.absval() + R(1) / 2).sgn() < 0)
        a = C(R(t.a.sgn()));
    else if (t.b.sgn() && (-t.b.absval() + R(1) / 2).sgn() < 0)
        a = imul(R(t.b.sgn()));
    else
        throw Tighten{"CSD: fourth-root sign"};
    return U0 * (z.bar() * a);
}
static Factorization decompose(const Proxy &t, const Box &sol) {
    // Form the two axes from the actual certified enclosure.
    auto &f = t.f;
    auto u = R(1) - sol.r, v = R(1) + sol.r;
    auto u2 = sq(u), v2 = sq(v);
    if (f.cache)
        f.cache->ensure(prec);
    V x;
    for (int j = 0; j < 3; j++)
        x[j] = (u2 + v2) * direction_coord(f, true, j) +
               sol.c * ((u2 - v2) * direction_coord(f, false, j) +
                        u * v * direction_coord(f, false, 3 + j));
    U ux = basis(x.unit());
    auto n = root(u2 + v2);
    u = u / n;
    v = v / n;
    U uy;
    uy[0][0] = uy[1][1] = C(u);
    uy[0][1] = C(-v);
    uy[1][0] = C(v);
    A P[2][2];
    R dd = f.cache ? R(1) : R(1) / R::from(t.d);
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            U h;
            for (int r = 0; r < 2; r++)
                for (int s = 0; s < 2; s++) {
                    auto &z = t.U[i + 4 * r][j + 4 * s];
                    h[r][s] = f.cache ? matrix_coord(f, i + 4 * r, j + 4 * s)
                                      : C(R::from(z.a), R::from(z.b)) * dd;
                }
            h = uy.dag() * h * ux;
            for (int r = 0; r < 2; r++)
                for (int s = 0; s < 2; s++)
                    P[r][s][i][j] = h[r][s];
        }
    A M = P[0][0], N = P[1][0], E = A::id();
    // The balanced spectrum of H gives a quadratic for the squares.
    // Take a nonzero column of each rank-one spectral projection.
    A H = M.dag() * M * R(2) - E, H2 = H * H;
    R s = H2.tr().a / 2, d = H.det().a;
    R a2 = (s + root(sq(s) - d * 4)) / 2, b2 = d / a2;
    R a = root(a2), b = root(b2);
    require_precision((a - b).sgn() > 0 && (R(1) - a).sgn() > 0, "paired spectrum");
    A A0, A1, B0h, B1;
    array<R, 4> cs, ss;
    array<R, 4> l = {a, b, -b, -a};
    for (int j = 0; j < 4; j++) {
        auto W = (H + E * l[j]) * (H2 - E * ((j == 0 || j == 3) ? b2 : a2));
        Col v = W.col(W.pivot()).unit();
        B0h.set(j, v);
        auto top = M * v, bot = N * v;
        cs[j] = top.len();
        ss[j] = bot.len();
        A0.set(j, top / cs[j]);
        A1.set(j, bot / ss[j]);
    }
    A R0 = A0.dag() * P[0][1], R1 = A1.dag() * P[1][1];
    for (int j = 0; j < 4; j++)
        for (int k = 0; k < 4; k++)
            B1[j][k] = R1[j][k] * cs[j] - R0[j][k] * ss[j];
    Factorization r{ux, uy, {A0, A1, B0h.dag(), B1}, {}, C(cs[0], ss[0]), C(cs[1], ss[1]), {}, {}};
    C p(R(1));
    for (int j = 0; j < 3; j++) {
        r.phases[j] = half(half(r.Qs[j].det()));
        p = p * r.phases[j];
    }
    r.phases[3] = p.bar();
    for (int j = 0; j < 4; j++)
        r.Qs[j] = r.Qs[j] * r.phases[j].bar();
    // Two ways to evaluate the very same relative matrices. Intersect
    // the enclosures when near-coincident eigenvalues cost many bits.
    r.TL = r.Qs[1] * r.Qs[0].dag();
    r.TR = r.Qs[2].dag() * r.Qs[3];
    if (a.top() < -8 || (a - b).top() < -8 || (R(1) - a).top() < -8 || b.top() < -8) {
        auto tighten = [](A &x, const A &K, const C &ph) {
            try {
                auto y = relative(K, ph);
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++) {
                        auto &z = x[i][j];
                        auto &t = y[i][j];
                        require_precision(arb_overlaps(z.a.v, t.a.v) && arb_overlaps(z.b.v, t.b.v),
                                          "polar intersection");
                        z = {intersect(z.a, t.a), intersect(z.b, t.b)};
                    }
            } catch (Tighten) {
            }
        };
        tighten(r.TL, N * M.dag() - P[1][1] * P[0][1].dag(), r.phases[0] * r.phases[1].bar());
        tighten(r.TR, N.dag() * P[1][1] - M.dag() * P[0][1], r.phases[2] * r.phases[3].bar());
    }
    return r;
}
struct Output {
    U F0, F1;
    C zV;
    A V0, Omega;
};
static Output output_symmetry(const Factorization &u) {
    const A &P = u.Qs[0];
    const A &Q1 = u.Qs[1];
    A T = u.TL;
    M3 N = exterior(T, false), Nt = N.rev();
    auto W = N - M3::id() * (N.tr() / 3);
    V k = kernel(W * W.rev() - W.rev() * W).unit(), u0 = (N - Nt) * k,
      u1 = cross(k, (W + W.rev()) * k);
    V w = (larger(u0.norm2(), u1.norm2()) ? u0 : u1).unit();
    U G = axis(w) * pauli(1);
    // Solve for the first quaternion from symmetry of the four-by-four matrix.
    // The simple crossing implies a one-dimensional nullspace.
    A H = kron(U::id(), G.dag()) * T;
    array<A, 4> blocks;
    for (int j = 0; j < 4; j++)
        blocks[j] = kron(mat(eq(j)).dag(), U::id()) * H;
    Q rows[12];
    int count = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < i; j++) {
            for (int l = 0; l < 4; l++) {
                C z = blocks[l][i][j] - blocks[l][j][i];
                rows[count][l] = z.a;
                rows[count + 1][l] = z.b;
            }
            count += 2;
        }
    M4 Rm;
    for (int i = 0; i < 3; i++) {
        Q v = rows[argmax<R>(12, [&](int j) { return rows[j].norm2(); })].unit();
        Rm[i] = v.a;
        if (i < 2)
            for (auto &y : rows)
                y = y - v * dot(v, y);
    }
    Q a;
    for (int i = 0; i < 4; i++)
        a[i] = Rm.remove(3, i).det() * (i % 2 ? -1 : 1);
    U F = mat(a.unit());
    auto yy = kron(pauli(1), pauli(1)), zz = kron(pauli(2), pauli(2));
    auto K = yy * P.rev() * kron(F, G).dag() * Q1;
    C z = half(direction((zz * K).tr().b, K.tr().a));
    auto V0 = pairrot(e(2), e(2), z);
    return {F, G, z, V0, V0 * K * V0};
}
} // namespace gate
