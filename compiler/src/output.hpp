#pragma once
#include "input.hpp"
namespace gate {
// The Y component vanishes for a symmetric SU(2) matrix.
static U symmetric_root(const U &m) {
    auto q = quatof(m);
    R d = (R(1) + q[0]) / 2;
    if (!nz(d))
        return pauli(2) * ii();
    auto t = root(d);
    return mat(Q{t, q[1] / (t * 2), R(), q[3] / (t * 2)});
}
struct Sectors {
    U F;
    V h;
    C zb, zt, zB, zC;
};
static Sectors conjugate_sectors(const U &a, const U &b, const V &d) {
    auto r0 = quatof(a.dag() * b);
    C zb = half(direction(cross(d, vec(r0))[1], -r0[2]));
    U w = rot(d, zb), P0 = a * w, P1 = b * w;
    auto r = quatof(P0.dag() * P1), s = quatof(P0.dag() * P0.conj());
    V v = cross(e(1), d);
    auto re = dot(vec(r), v), rd = dot(vec(r), d), se = dot(vec(s), v), sd = dot(vec(s), d);
    C zt = half(direction(-s[0] * re + se * r[0], se * rd - sd * re));
    U T = rot(d, zt), P = P0 * T;
    auto rb = quatof(P.dag() * P1 * T.dag()), rc = quatof(P.dag() * P1.conj() * T);
    V hb{rb[1], R(), rb[3]}, hc{rc[1], R(), rc[3]};
    // Both vectors are parallel. The longer one is the more stable axis.
    V h = larger(hb.norm2(), hc.norm2()) ? hb : hc;
    h = nz(h.norm2()) ? h.unit() : e(2);
    C zB = half(direction(rb[0], dot(hb, h))), zC = half(direction(rc[0], dot(hc, h)));
    return {P * rot(h, zB) * rot(h, zC), h, zb, zt, zB, zC};
}
static void last_three(Word &word, const A &G, const C &ey) {
    U I = U::id(), Y = pauli(1);
    A O = G.dag() * kron(Y, I) * G;
    V b = local(O, false);
    V m{b[2], 0, -b[0]};
    m = nz(m.norm2()) ? m.unit() : e(0);
    C zo(R(1));
    if (nz(b.norm2())) {
        R h = b.len();
        zo = half(direction(dot(b / h, cross(m, corr(O).row(1))), -h));
    }
    A E = pairrot(e(1), m, zo);
    A F = E.dag() * O * E;
    V a = local(F);
    M3 t = corr(F);
    V d0 = t.row(t.rev().pivot()), v;
    if (nz(d0.norm2())) {
        d0 = d0.unit();
        v = t * d0;
    } else
        d0 = e(0);
    C zr = half(direction(cross(m, d0)[1], -d0[1]));
    U Ry = rot(m, zr);
    V d = axisof(Ry.dag() * axis(d0) * Ry);
    d[1] = R();
    R an = posnorm(a.norm2()), cn = posnorm(v.norm2());
    require_precision(an.sgn() || cn.sgn(), "output: orthogonal frame");
    V z = an.sgn() ? a / an : perp(v);
    V x = cn.sgn() ? v / cn : perp(z);
    U L = rotate_basis(z, x);
    C zk = half(direction(an, -cn));
    A T = E * kron(L, Ry) * pairrot(e(1), d, zk);
    C quarter(rt(), rt());
    U f = rot(0, quarter);
    V n = axisof(L.dag() * Y * L);
    auto P = kron(f.dag(), I) * G * T;
    auto A0 = block(P, 0, 0), A1 = block(P, 1, 1);
    C det0 = A0.det(), p0 = half(det0);
    // Either square root for A1 works if its sign is carried through.
    C p1 = p0.bar(), u(R(1));
    if (det0.a.sgn() < 0 && !nz(det0.b)) {
        p1 = ii();
        u = ii();
    }
    auto S = conjugate_sectors(A0 * p0.bar(), A1 * p1.bar(), d);
    C y = half(p0 * ii() * p1.bar() * ey), w = p0 * (u * y).bar();
    U plus = rot(2, S.zt.bar()) * rot(1, zk.bar()), minus = rot(2, S.zt) * rot(1, zk);
    Q q = quatof(plus * minus.dag());
    q[1] = R();
    auto [J, j, zJ] = su_root(q);
    word.local(rot(2, u), f * rot(2, y), S.F);
    word.tri(e(2), S.h, w, S.zC.bar(), S.zB.bar());
    word.tri(j, d, C(R(1)), S.zb.bar(), zJ);
    word.local(I, J.dag() * plus * rot(n, quarter.bar()), I);
    word.tri(n, m, quarter, zr.bar(), zo.bar());
    word.local(I, L.dag(), I);
}
static Boundary finish_output(Word &word, const Factorization &u, const Output &left, const V &mR) {
    auto &K = left.Omega;
    R tau = K.tr().b / 4;
    M3 B = corr(K), D = corr(K, true);
    V n, m, p = D.col(D.pivot());
    C zl;
    if (nz(p.norm2())) {
        p = p.unit();
        auto t = D.rev() * p;
        R h = t.len();
        V q = t / h;
        m = normal(q, cross(e(2), mR));
        V k = cross(B * cross(q, m), p);
        n = normal(p, k * tau + (B * m) * h);
        zl = half(direction(-dot(n, k), h));
    } else {
        n = B.col(B.pivot());
        n = nz(n.norm2()) ? n.unit() : e(0);
        m = e(2);
        zl = half(direction((B.rev() * n)[2], tau));
    }
    A El = pairrot(n, m, zl);
    auto C0 = corr(El.dag() * K * El.dag());
    V x = C0.col(C0.pivot()).unit(), y = (C0.rev() * x).unit();
    auto Y = pauli(1), I = U::id();
    U Da = symmetric_root(Y * axis(x)), Db = symmetric_root(Y * axis(y));
    A Ap = u.Qs[0] * left.V0 * El.dag();
    Q g = quatof(left.F0);
    R cc = posnorm(sq(g[0]) + sq(g[1]) + sq(g[3]));
    U Ga = cc.sgn() ? symmetric_root(mat(Q{g[0] / cc, g[1] / cc, 0, g[3] / cc})) : I;
    U Gb = symmetric_root(left.F1);
    A H = kron(Ga, Gb).dag() * Ap * kron(Da, Db).dag();
    word.local(I, Ga, Gb);
    last_three(word, H, C(cc, g[2]));
    word.local(I, Da, Db);
    return {n, m, zl};
}
struct Center {
    U left, right, middle;
    C u, v;
};
static Center meridian(const V &l, const V &r, const C &z) {
    V h{l[0], l[1], 0}, g{r[0], r[1], 0};
    if (larger(g.norm2(), h.norm2()))
        h = g;
    h = nz(h.norm2()) ? h.unit() : e(0);
    U common = rot(2, half(C(h[0], -h[1])));
    auto make = [&](const V &v) { return common * rot(1, half(C(v[2], -dot(v, h)))); };
    auto L = make(l), R0 = make(r);
    auto H = L.dag() * rot(2, z) * R0;
    C a = H[0][0], b = H[0][1];
    R na = posnorm(norm2(a)), nb = posnorm(norm2(b));
    C ha = na.sgn() ? a / na : C(R(1)), hb = nb.sgn() ? b / nb : C(R(1));
    C u = half(ha * hb);
    return {L, R0, mat(Q{na, 0, nb, 0}), u, ha * u.bar()};
}
static void center(Word &word, const Factorization &u, const Boundary &l, const Boundary &r) {
    C qt(rt(), rt()), s0 = half(u.z0), s1 = half(u.z1);
    C p1 = qt * (s0 * s1).bar(), p2 = s0.bar() * s1;
    auto a = meridian(l.n, r.n, p1), b = meridian(l.m, r.m, p2);
    C mu = half(u.phases[0] * u.phases[1]);
    U f = rot(0, qt);
    U left = rot(2, u.phases[0] * mu.bar()) * rot(1, qt.bar()) * f;
    U right = f.dag() * rot(2, mu * u.phases[2]);
    word.local(left, a.left, b.left);
    word.tri(e(2), e(2), a.u, b.u, l.z);
    word.local(U::id(), a.middle, b.middle);
    word.tri(e(2), e(2), a.v, b.v, r.z);
    word.local(right, a.right.dag(), b.right.dag());
}
struct Gates {
    Word word;
    int chart, root_count;
};
static const char *stage = "input";
static Gates recover(const Proxy &proxy, const Box &axes) {
    stage = "csd";
    auto f = decompose(proxy, axes);
    stage = "reflection";
    auto l = output_symmetry(f);
    stage = "right";
    auto i = prepare_input(f, l);
    Word w;
    w.local(f.uy, U::id(), U::id());
    stage = "left";
    auto left = finish_output(w, f, l, i.mR);
    stage = "right_outer";
    auto right = finish_input(i, left.n);
    stage = "center";
    center(w, f, left, right.edge);
    stage = "write";
    right.append(w, i);
    w.local(f.ux.dag(), U::id(), U::id());
    w.finish();
    return {w, i.chart, i.roots};
}
} // namespace gate
