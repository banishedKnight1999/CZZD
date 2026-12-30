#pragma once
// Rounded unitary with the prescribed residues from Appendix C.1.
// Exact Gaussian-integer inverse Cayley map and trace frame. GMP only.
#include <array>
#include <memory>
#include <gmpxx.h>
#include <iostream>
#include <algorithm>
#include <stdexcept>
using namespace std;
using Z = mpz_class;
struct G {
    Z a, b;
    G(Z a = 0, Z b = 0) : a(std::move(a)), b(std::move(b)) {}
    G operator+(const G &x) const { return {a + x.a, b + x.b}; }
    G operator-(const G &x) const { return {a - x.a, b - x.b}; }
    G operator-() const { return {-a, -b}; }
    G operator*(const G &x) const { return {a * x.a - b * x.b, a * x.b + b * x.a}; }
    G mul(const Z &n) const { return {a * n, b * n}; }
    G bar() const { return {a, -b}; }
    Z norm() const { return a * a + b * b; }
    bool operator!=(const G &x) const { return a != x.a || b != x.b; }
    void out() const { cout << a << ' ' << b << ' '; }
};
using M = array<array<G, 8>, 8>;
M adj(const M &m) {
    M u;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            u[i][j] = m[j][i].bar();
    return u;
}
M mul(const M &x, const M &y) {
    M u;
    for (int i = 0; i < 8; ++i)
        for (int k = 0; k < 8; ++k)
            for (int j = 0; j < 8; ++j)
                u[i][j] = u[i][j] + x[i][k] * y[k][j];
    return u;
}
// Reverse differentiation of subset-minor recurrence computes all cofactors together.
G det(const M &m, M *ad = nullptr) {
    G t[256], g[256];
    t[0] = G(1);
    for (int s = 1; s < 256; ++s) {
        int i = __builtin_popcount(s) - 1, sg = 1;
        for (int j = 7; j >= 0; --j)
            if (s >> j & 1) {
                auto a = m[i][j] * t[s ^ (1 << j)];
                t[s] = sg > 0 ? t[s] + a : t[s] - a;
                sg = -sg;
            }
    }
    if (ad) {
        g[255] = G(1);
        for (int s = 255; s > 0; --s) {
            int i = __builtin_popcount(s) - 1, sg = 1;
            for (int j = 7; j >= 0; --j)
                if (s >> j & 1) {
                    int p = s ^ (1 << j);
                    G v = sg > 0 ? g[s] : -g[s];
                    sg = -sg;
                    (*ad)[j][i] = (*ad)[j][i] + v * t[p];
                    g[p] = g[p] + v * m[i][j];
                }
        }
    }
    return t[255];
}
template <class A> size_t width(const A &a) {
    size_t l = 0;
    for (auto &v : a)
        l = max(l, mpz_sizeinbase(v.get_mpz_t(), 2));
    return l;
}
struct ProxyBalls;
struct Frame {
    array<Z, 3> e;
    array<Z, 6> h;
    M u;
    long bits;
    std::shared_ptr<ProxyBalls> cache{};
};
// Only the two direction vectors need exact integers. Do not compute
// a rational polynomial frame with 640 large common-denominator entries.
template <class T>
static array<T, 6> transverse(const array<T, 3> &x, const array<T, 3> &z, int axis) {
    // e_axis cross ((u^2-v^2) T_z + 2uv T_x)
    int j = (axis + 1) % 3, k = (axis + 2) % 3;
    array<T, 6> h{};
    h[j] = -z[k];
    h[k] = z[j];
    h[j + 3] = -(x[k] * 2);
    h[k + 3] = x[j] * 2;
    return h;
}
Frame frame(const M &u, int axis = 1, long E = 0, long H = 0) {
    array<Z, 3> x{}, z{}, e{};
    for (int k = 0; k < 3; ++k)
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++) {
                G a = k == 2 ? (j < 4 ? u[i][j] : -u[i][j]) : u[i][j ^ 4];
                if (k == 1)
                    a = a * G(0, j < 4 ? 1 : -1);
                x[k] += a.a * u[i ^ 4][j].a + a.b * u[i ^ 4][j].b;
                auto g = Z(a.a * u[i][j].a + a.b * u[i][j].b);
                if (i < 4)
                    z[k] += g;
                else
                    z[k] -= g;
            }
    for (int i = 0; i < 3; ++i)
        e[i] = x[(i + 1) % 3] * z[(i + 2) % 3] - x[(i + 2) % 3] * z[(i + 1) % 3];
    if (e[1] == 0)
        throw runtime_error("axis minor");
    auto h = transverse(x, z, axis);
    long gap = (E && H) ? (E - H) : (long(width(e)) - long(width(h)));
    for (auto &v : e)
        v <<= max(0L, -gap);
    for (auto &v : h)
        v <<= max(0L, gap);
    return Frame{e, h, u, 0};
}

static constexpr int anchor[128] = {
    996, 608, 634, 556, 789, 13,  608, 634, 220, 970, 867, 427, 246, 634, 220, 608, 220, 996, 349,
    996, 996, 970, 841, 608, 220, 582, 763, 220, 841, 246, 582, 582, 608, 453, 246, 582, 996, 401,
    453, 970, 13,  815, 375, 634, 815, 970, 13,  168, 841, 401, 841, 815, 220, 168, 582, 660, 970,
    401, 608, 220, 220, 375, 970, 763, 815, 427, 168, 375, 608, 194, 789, 815, 763, 65,  401, 246,
    427, 815, 39,  427, 970, 737, 194, 375, 13,  582, 996, 401, 608, 789, 789, 427, 996, 763, 246,
    789, 13,  789, 608, 427, 65,  815, 867, 996, 375, 194, 841, 841, 582, 634, 13,  194, 194, 246,
    789, 608, 246, 349, 401, 815, 841, 375, 13,  13,  401, 168, 194, 660};
// The matrix entries at this interface are the retained grid numerators.
struct Proxy {
    M U;
    Z d;
    Frame f;
};
static G minor_det(const M &m, int n) {
    G t[256];
    t[0] = G(1);
    for (int s = 1; s < (1 << n); ++s) {
        int i = __builtin_popcount(s) - 1, sg = 1;
        for (int j = n - 1; j >= 0; --j)
            if (s >> j & 1) {
                G v = m[i][j] * t[s ^ (1 << j)];
                t[s] = (sg > 0 ? t[s] + v : t[s] - v);
                sg = -sg;
            }
    }
    return t[(1 << n) - 1];
}
// Fraction-free elimination on an accretive matrix. Its leading
// principal blocks are nonsingular since Re(X) in the Hermitian sense
// is M* M > 0. The scaled result solves X adj(X) = det(X) I.
static inline G exact_quot(const G &x, const G &dv, const Z &d2) {
    G q = x * dv.bar();
    mpz_divexact(q.a.get_mpz_t(), q.a.get_mpz_t(), d2.get_mpz_t());
    mpz_divexact(q.b.get_mpz_t(), q.b.get_mpz_t(), d2.get_mpz_t());
    return q;
}
static G bareiss(M t, M &b) {
    G prev(1);
    for (int i = 0; i < 8; i++)
        b[i][i] = G(1);
    for (int k = 0; k < 7; k++) {
        G pivot = t[k][k];
        if (!pivot.a && !pivot.b)
            throw runtime_error("zero pivot");
        Z d = prev.norm();
        for (int i = k + 1; i < 8; i++) {
            auto eliminate = [&](const G &a, const G &v) -> G {
                G val = pivot * a - t[i][k] * v;
                return k ? exact_quot(val, prev, d) : val;
            };
            for (int j = k + 1; j < 8; j++)
                t[i][j] = eliminate(t[i][j], t[k][j]);
            for (int j = 0; j < k; j++)
                b[i][j] = eliminate(b[i][j], b[k][j]);
            b[i][k] = -t[i][k];
            b[i][i] = pivot;
        }
        prev = pivot;
    }
    G z = t[7][7];
    for (int i = 6; i >= 0; i--) {
        G pivot = t[i][i];
        Z d = pivot.norm();
        for (int j = 0; j < 8; j++) {
            G u = i >= j ? z * b[i][j] : G();
            for (int k = i + 1; k < 8; k++)
                u = u - t[i][k] * b[k][j];
            b[i][j] = exact_quot(u, pivot, d);
        }
    }
    return z;
}
// For the chart, compare the two choices in the last row using only
// one trailing-block elimination. One leading minor is already known.
static int chart_row(M &t, int i, const Z &scale, const G &prev, G &out) {
    G delta = prev.mul(scale);
    G val = t[i][i];
    G pos = delta + val, neg = delta - val;
    int s = pos.norm() >= neg.norm() ? 1 : -1;
    out = s == 1 ? pos : neg;
    Z den = prev.norm();
    if (!den)
        throw runtime_error("zero chart minor");
    for (int j = i + 1; j < 8; j++) {
        for (int k = i + 1; k < 8; k++) {
            G v = out * t[j][k] - t[j][i] * t[i][k].mul(s);
            t[j][k] = i ? exact_quot(v, prev, den) : v;
        }
    }
    return s;
}
struct CayleyData {
    M m, X;
    array<int, 8> signs;
    int sign;
};
static CayleyData cayley_inputs(const M &grid, long p) {
    Z scale = Z(1) << (p + 54);
    int pos = 0, sign = 1;
    array<int, 8> sg;
    auto lift = [&](const Z &v) {
        Z x = v << 10;
        Z diff = scale * anchor[pos++] - x + 504;
        return Z(x + mpz_fdiv_ui(diff.get_mpz_t(), 1009) - 504);
    };
    M m;
    for (int i = 0; i < 8; i++) {
        for (int j = 0; j < 8; j++) {
            auto a = lift(grid[i][j].a);
            auto b = lift(grid[i][j].b);
            m[i][j] = G(a, b);
        }
    }
    M t = m;
    G prev(1);
    for (int i = 0; i < 8; i++) {
        G pivot;
        sg[i] = chart_row(t, i, scale, prev, pivot);
        if (pivot.norm() < (Z(1) << (2 * (i + 1) * (p + 54))))
            throw runtime_error("unsafe Cayley chart");
        prev = pivot;
        if (sg[i] < 0)
            for (auto &z : m[i])
                z = -z;
        m[i][i].a += scale;
        sign *= sg[i];
    }
    M mt = adj(m), X = mul(mt, m);
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            X[i][j] = X[i][j] + (mt[i][j] - m[i][j]).mul(scale);
    return {std::move(m), std::move(X), sg, sign};
}
Proxy make_proxy(const M &grid, long p) {
    auto [m, X, sg, sign] = cayley_inputs(grid, p);
    M mt = adj(m), ad;
    Z scale = Z(1) << (p + 54);
    G z = bareiss(X, ad);
    Z D = z.norm();
    if (getenv("PARITY_AUDIT")) {
        M old;
        if (det(X, &old) != z)
            throw runtime_error("determinant cross-check");
        for (int j = 0; j < 8; j++)
            for (int k = 0; k < 8; k++)
                if (ad[j][k] != old[j][k])
                    throw runtime_error("cofactor cross-check");
        for (int j = 0; j < 8; j++) {
            G v = minor_det(m, j + 1);
            if (v.norm() < (Z(1) << (2 * (j + 1) * (p + 54))))
                throw runtime_error("Cayley prefix cross-check");
        }
    }
    if (D <= 0 || mpz_divisible_ui_p(D.get_mpz_t(), 1009) ||
        mpz_sizeinbase(D.get_mpz_t(), 2) > size_t(32 * p + 1792))
        throw runtime_error("proxy denominator");
    M Y = mul(mul(m, ad), mt), U;
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            U[i][j] =
                (Y[i][j].mul(2) - (i == j ? z : G())).mul(sg[i]) * (j < 7 ? z.bar() : z.mul(sign));
    Z d2 = D * D;
    const M gram = mul(adj(U), U);
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            if (gram[i][j] != (i == j ? G(d2) : G()))
                throw runtime_error("nonunitary");
    // Sylvester's determinant identity gives det(2M X^{-1} M* - I)
    // = det(X*) / det(X). The last column multiplier cancels this phase.
    // Direct expansion of det(U) is also available as an independent audit.
    if (getenv("PARITY_AUDIT") && det(U) != G(d2 * d2 * d2 * d2))
        throw runtime_error("incorrect determinant");
    int pos = 0;
    Z residual = 0;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j) {
            for (const Z *x : {&U[i][j].a, &U[i][j].b}) {
                Z a = *x - D * anchor[pos++];
                if (!mpz_divisible_ui_p(a.get_mpz_t(), 1009))
                    throw runtime_error("incorrect residue");
            }
            residual += (U[i][j].mul(scale) - grid[i][j].mul(D << 10)).norm();
        }
    if ((residual << (2 * (p + 13))) >= (scale * D) * (scale * D))
        throw runtime_error("proxy distance");
    auto f = frame(U);
    f.bits = (long)mpz_sizeinbase(D.get_mpz_t(), 2);
    return Proxy{U, D, std::move(f)};
}
