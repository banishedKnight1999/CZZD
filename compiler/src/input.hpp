#pragma once
#include "csd.hpp"
namespace gate {
struct RotationRoot {
    U mat;
    V n;
    C z;
};
static RotationRoot su_root(const Q &q) {
    auto v = vec(q);
    V n = e(2);
    C z;
    if (nz(v.norm2())) {
        auto h = v.len();
        n = v / h;
        z = half(C(q[0], h));
    } else
        z = q[0].sgn() > 0 ? C(R(1)) : ii();
    return {rot(n, z), n, z};
}
static U sector(const A &h, const V &m, long s) {
    U proj = (U::id() + axis(m) * R(s)) / 2, t;
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            for (int x = 0; x < 2; x++)
                for (int y = 0; y < 2; y++)
                    t[i][j] = t[i][j] + h[2 * i + x][2 * j + y] * proj[y][x];
    return t;
}
static Q conjugator(const Q &a, const Q &b, const Q &row) {
    Q u = eq(3), v = u;
    if (nz(vec(a).norm2())) {
        auto h = vec(a).len();
        u = quat(R(), vec(a) / h);
        v = quat(R(), vec(b) / h);
    }
    auto project = [&](const Q &t) { return (t - mul(mul(v, t), u)) * R::pow2(-1); };
    Q r = project(row);
    if (nz(r.norm2()))
        return mul(v, r) / r.len();
    array<Q, 4> cols;
    for (int i = 0; i < 4; i++)
        cols[i] = project(eq(i));
    int k = argmax<R>(4, [&](int i) { return cols[i][i]; });
    return cols[k] / root(cols[k][k]);
}
struct InputAxis {
    V p;
    Q rotation;
    int chart, roots;
};
static InputAxis input_axis(const array<U, 4> &h) {
    array<Q, 4> real, imag;
    M3 gram;
    for (int j = 0; j < 4; j++) {
        real[j] = quatof(h[j]);
        imag[j] = quatof(h[j] * (-ii()));
        if (j > 0) {
            auto k = h[0].dag() * h[j];
            gram.set(j - 1, axisof(k + k.dag()) * R(2));
        }
    }
    auto lift = [&](const R &a, const R &b) {
        M4 x;
        for (int i = 0; i < 3; i++)
            x.set(i, real[i + 1] * a + imag[i + 1] * b);
        return x;
    };
    auto eval = [&](const R &a, const R &b) { return lift(a, b).remove(0, 3).det(); };
    int dirs[][2] = {{0, 1}, {1, 0}, {1, 1}, {1, -1}};
    array<R, 4> vs;
    for (int i = 0; i < 4; i++)
        vs[i] = eval(dirs[i][0], dirs[i][1]);
    int j = argmax<R>(4, [&](int i) { return vs[i].absval(); });
    long a = dirs[j][0], b = dirs[j][1];
    R c3 = vs[j], c0 = eval(b, -a), plus = eval(b + a, -a + b), minus = eval(b - a, -a - b);
    Cubic t({c0, (plus - minus) / 2 - c3, (plus + minus) / 2 - c0, c3});
    M4 X = lift(R(b) + t.real.front() * a, R(-a) + t.real.front() * b);
    Q rho;
    for (int i = 1; i < 4; i++)
        rho[i] = X.remove(i, 3).det() * (i % 2 ? -1 : 1);
    V p;
    for (int i = 0; i < 3; i++) {
        M4 z;
        z.set(0, real[0]);
        z.set(1, imag[0]);
        z.set(2, X.col((i + 1) % 3));
        z.set(3, X.col((i + 2) % 3));
        p[i] = z.det();
    }
    auto u = p.unit();
    return {u, mul(rho, quat(R(), gram * u)).unit(), j, int(t.real.size())};
}
struct Input {
    V p, q, m, n, axis0, d, vl, w, mR;
    C zv, zd, zu, za, zb, zg, zt;
    R hc, hv;
    A Wt, obs;
    int chart, roots;
};
static Input prepare_input(const Factorization &f, const Output &left) {
    const auto &D = f.Qs[3];
    A H = f.TR;
    array<U, 4> h;
    for (int i = 0; i < 4; i++) {
        U sig = pauli((i + 3) % 4);
        for (int j = 0; j < 2; j++)
            for (int k = 0; k < 2; k++)
                h[i] = h[i] + block(H, j, k) * sig[k][j];
        h[i] = h[i] / 2;
    }
    auto [p, quat0, chart, roots] = input_axis(h);
    U corr0;
    for (int k = 0; k < 3; k++)
        corr0 = corr0 + h[k + 1] * p[k];
    auto hp = h[0] + corr0, hm = h[0] - corr0;
    auto gp = axisof(hp.dag() * hp), gm = axisof(hm.dag() * hm);
    R scale = gp.len();
    auto a = gp / scale, b = gm / scale;
    auto v = vec(quat0);
    V q;
    C zv(R(1)), zd(R(1));
    if (nz(v.norm2())) {
        auto nv = v.len();
        q = v / nv;
        zv = half(C(quat0[0], -nv));
    } else
        q = nz((gp - gm).norm2()) ? perp(gp - gm) : e(2);
    U Rv = rot(q, zv);
    auto z = sq(dot(a, q)), dn = R(1) - z;
    if (nz(dn))
        zd = half(half(C(dot(a, b) - z, -dot(q, cross(a, b))) / dn));
    U mid = rot(q, zd) * Rv.dag();
    V m = axisof(mid * axis(a) * mid.dag());
    A rotv = kron(U::id(), Rv), Ed = pairrot(p, q, zd);
    A aligned = Ed * rotv * H * rotv * Ed.dag();
    U plus = sector(aligned, m, 1), minus = sector(aligned, m, -1);
    C w = half(plus.det());
    auto vp = quatof(plus * w.bar()), vm = quatof(minus * w);
    C zu = half(direction(dot(p, vec(vp) - vec(vm)), vp[0] - vm[0]));
    auto Ru = rot(p, zu);
    auto v0 = quatof(Ru * mat(vp) * Ru), v1 = quatof(Ru * mat(vm) * Ru);
    A C0 = Ed * kron(Ru, Rv).dag() * D.dag();
    A zz = kron(pauli(2), pauli(2));
    auto flip = pauli_sandwich(C0.rev(), 1, 1);
    auto row = [&](const A &h) {
        Q r;
        r[0] = h.tr().b;
        for (int j = 0; j < 3; j++) {
            R a;
            for (int k = 0; k < 3; k++)
                accum(a, m[k], component(h, j, k).a);
            r[j + 1] = a * 4;
        }
        return r;
    };
    auto zV2 = left.zV * left.zV;
    Q erow = row(C0 * flip) * zV2.a + row((C0 * zz * flip) * ii()) * zV2.b;
    auto [qr, n, zg] = su_root(conjugator(v0, v1, erow));
    auto qt = quatof(qr * mat(v0) * qr.dag());
    C za = half(direction(dot(n, vec(qt)), qt[0])), zb = half(w.bar());
    U qa = rot(n, za);
    V h0 = vec(quatof(qa * mat(qt) * qa));
    A minusH = kron(qa, rot(m, zb)).dag() * pairrot(n, m, zg) * C0 * left.V0;
    // Normal to the active plane from the off-diagonal skew block.
    M3 L = exterior(minusH, true);
    V r = kernel(L.rev());
    if (nz(r.norm2()))
        r = r.unit();
    else {
        V v = L.col(L.pivot());
        r = nz(v.norm2()) ? perp(v) : e(2);
    }
    C zt2 = direction(dot(h0, cross(n, r)), dot(h0, r)), zt = half(zt2);
    R hc = dot(n, h0) * zt2.b;
    V vs = h0 + n * ((zt2.a - R(1)) * dot(n, h0));
    U Rt = rot(n, zt);
    A Wt = minusH.dag() * kron(Rt.dag(), U::id());
    R hv = posnorm(vs.norm2());
    V b0 = hv.sgn() ? vs / hv : axisof(Rt * axis(perp(r)) * Rt.dag());
    A obs = Wt * kron(axis(b0), U::id()) * Wt.dag();
    auto vl = local(obs);
    M3 cv = corr(obs);
    V d = cv.col(cv.pivot()), wr, mR = e(2);
    if (nz(d.norm2())) {
        d = d.unit();
        wr = cv.rev() * d;
        mR = wr.unit();
    } else
        d = nz(vl.norm2()) ? perp(vl) : e(2);
    return {p,  q,  m,  n,  b0, d,  vl, wr, mR,  zv,    zd,
            zu, za, zb, zg, zt, hc, hv, Wt, obs, chart, roots};
}
struct Boundary {
    V n, m;
    C z;
};
struct Outer {
    Boundary edge;
    V a, b;
    C zs, zz;
    U k1, k2;
    void append(Word &word, const Input &i) const {
        word.tri(a, b, zs, C(R(1)), zz);
        word.local(U::id(), k1, k2);
        word.tri(i.n, i.m, i.za * i.zt.bar(), i.zb, i.zg);
        word.tri(i.p, i.q, i.zu, i.zv, i.zd);
    }
};
static Outer finish_input(const Input &i, const V &nL) {
    V nR = nL;
    C zE(R(1));
    A E = A::id();
    if (nz(i.w.norm2())) {
        V h = cross(e(2), nL), k = cross(h, i.d);
        nR = nz(k.norm2()) ? k.unit() : perp(i.d);
        R ell = dot(i.d, cross(nR, i.vl));
        zE = half(direction(-ell, i.w.len()));
        E = pairrot(nR, i.mR, zE);
    }
    auto an = local(E.dag() * i.obs * E);
    C zs = half(C(i.hc, -i.hv));
    U Ba = basis(an), Bv = basis(i.axis0);
    A F = kron(Ba.dag() * rot(an, zs), U::id()) * E.dag() * i.Wt * kron(Bv, U::id());
    U Fp = block(F, 0, 0), Fm = block(F, 1, 1);
    auto zeta = half(Fp.det());
    U vp = Fp * zeta.bar(), vm = Fm * zeta;
    auto [J, bn, zz] = su_root(quatof(vp * vm.dag()));
    return {{nR, i.mR, zE}, an, bn, zs, zz, rot(an, zeta) * Ba * Bv.dag(), J.dag() * vp};
}
} // namespace gate
