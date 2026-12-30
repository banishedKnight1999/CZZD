#pragma once
#include "projected.hpp"
template <class T> using Mat = array<array<Zc<T>, 4>, 4>;
template <class T> inline Mat<T> product(const Mat<T> &a, const Mat<T> &b, bool left_star = false) {
    Mat<T> c;
    for (int i = 0; i < 4; ++i)
        for (int k = 0; k < 4; ++k) {
            const auto x = left_star ? a[k][i].bar() : a[i][k];
            for (int j = 0; j < 4; ++j) {
                auto &t = c[i][j];
                auto &v = b[k][j];
                accum(t.a, x.a, v.a);
                subtract(t.a, x.b, v.b);
                accum(t.b, x.a, v.b);
                accum(t.b, x.b, v.a);
            }
        }
    return c;
}
template <class T> inline Mat<T> line(const Mat<T> &a, const Mat<T> &b, const T &x) {
    Mat<T> c;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            c[i][j] = a[i][j];
            accum(c[i][j].a, b[i][j].a, x);
            accum(c[i][j].b, b[i][j].b, x);
        }
    return c;
}
// In this file adjoints affect only the two formal components of Zc.
// The same identities hold for complex c and for differential jets.
template <class T> inline Mat<T> gram4(const Mat<T> &m) {
    Mat<T> q;
    for (int j = 0; j < 4; j++) {
        for (int k = 0; k < 4; k++) {
            const auto &x = m[k][j];
            T &a = q[j][j].a;
            accum(a, x.a, x.a);
            accum(a, x.b, x.b);
            for (int i = 0; i < j; i++) {
                auto &t = q[i][j];
                const auto &y = m[k][i];
                accum(t.a, y.a, x.a);
                accum(t.a, y.b, x.b);
                accum(t.b, y.a, x.b);
                subtract(t.b, y.b, x.a);
            }
        }
        for (int i = 0; i < j; i++)
            q[j][i] = q[i][j].bar();
    }
    return q;
}
template <class T> inline T trprod(const Mat<T> &a, const Mat<T> &b) {
    T out{};
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < i; ++j) {
            accum(out, a[i][j].a, b[i][j].a);
            accum(out, a[i][j].b, b[i][j].b);
        }
    out = out + out;
    for (int j = 0; j < 4; j++)
        accum(out, a[j][j].a, b[j][j].a);
    return out;
}
template <class T> inline T trace3(const Mat<T> &a) {
    T diag{}, pairs{}, tri{};
    for (int i = 0; i < 4; i++) {
        const T &d = a[i][i].a;
        accum(diag, d, d * d);
        for (int j = i + 1; j < 4; j++) {
            const auto &x = a[i][j];
            accum(pairs, d + a[j][j].a, x.a * x.a + x.b * x.b);
            for (int k = j + 1; k < 4; k++) {
                auto v = x * a[j][k];
                accum(tri, v.a, a[i][k].a);
                accum(tri, v.b, a[i][k].b);
            }
        }
    }
    T t = pairs + tri + tri;
    return diag + t + t + t;
}
template <class T> inline T det3(const T (&m)[3][3]) {
    return m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) +
           m[0][1] * (m[1][2] * m[2][0] - m[1][0] * m[2][2]) +
           m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
}
// E_j = (Y tensor Z, iY tensor I, -Y tensor X).
// Each row has one nonzero entry. Compute the two terms of each 2x2
// minor together to avoid the full fourth-order tensor contraction.
template <class T> inline T symmetry(const Mat<T> &l, const Zc<T> *alpha = nullptr) {
    // E has rows (-i,i,0,0), (1,1,0,0), (0,0,i,i) on the
    // index pairs 02,13,03,12. Each minor enters E M E^*/2 only once.
    Zc<T> temp[3][4], N[3][3];
    for (int j = 0; j < 4; j++) {
        int c = j & 1, d = 2 + ((j ^ (j >> 1)) & 1);
        Zc<T> m[4];
        for (int i = 0; i < 4; i++) {
            int u = i & 1, v = 2 + ((i ^ (i >> 1)) & 1);
            m[i] = l[u][c] * l[v][d] - l[v][c] * l[u][d];
        }
        auto x = m[1] - m[0], y = m[2] + m[3];
        temp[0][j] = {-x.b, x.a};
        temp[1][j] = m[0] + m[1];
        temp[2][j] = {-y.b, y.a};
    }
    for (int i = 0; i < 3; i++) {
        auto &m = temp[i];
        auto x = (m[0] - m[1]) / 2, y = (m[2] + m[3]) / 2;
        N[i][0] = {-x.b, x.a};
        N[i][1] = (m[0] + m[1]) / 2;
        N[i][2] = {y.b, -y.a};
    }
    // Subtraction of any complex scalar matrix preserves the commutator.
    // Remove its trace to keep small residuals separate from the identity.
    auto t0 = (N[0][0] + N[1][1] + N[2][2]) / 3;
    for (int i = 0; i < 3; i++)
        N[i][i] = N[i][i] - t0;
    T A[3][3];
    if (alpha) {
        // L=alpha*I+l. The nonscalar part linear in l is skew and
        // contributes -i*alpha*Tr[(I x sigma_k) l]/2 to entry (i,j).
        auto x = l[0][1] + l[2][3], y = l[1][0] + l[3][2], z = x - y;
        Zc<T> b[3] = {x + y, Zc<T>(-z.b, z.a), l[0][0] + l[2][2] - l[1][1] - l[3][3]};
        auto a = Zc<T>(alpha->b, -alpha->a);
        Zc<T> anti[3][3], sym[3][3];
        for (int i = 0; i < 3; i++) {
            int j = (i + 1) % 3;
            anti[i][j] = (N[i][j] - N[j][i] + a * b[(i + 2) % 3]) / 2;
            anti[j][i] = -anti[i][j];
            sym[i][i] = N[i][i];
            sym[i][j] = sym[j][i] = (N[i][j] + N[j][i]) / 2;
        }
        for (int i = 0; i < 3; i++)
            for (int j = i; j < 3; j++) {
                T v{};
                for (int k = 0; k < 3; k++) {
                    accum(v, anti[i][k].a, sym[j][k].a);
                    accum(v, anti[i][k].b, sym[j][k].b);
                    accum(v, anti[j][k].a, sym[i][k].a);
                    accum(v, anti[j][k].b, sym[i][k].b);
                }
                A[i][j] = A[j][i] = v + v;
            }
        return det3(A);
    }
    for (int i = 0; i < 3; i++)
        for (int j = i; j < 3; j++) {
            T m{};
            for (int k = 0; k < 3; k++) {
                accum(m, N[i][k].a, N[j][k].a);
                accum(m, N[i][k].b, N[j][k].b);
                subtract(m, N[k][i].a, N[k][j].a);
                subtract(m, N[k][i].b, N[k][j].b);
            }
            A[i][j] = A[j][i] = m;
        }
    return det3(A);
}
template <class T> struct Polar {
    const Mat<T> &K;
    Mat<T> neg;
    T s, r, offset;
    Zc<T> scalar;
    bool shift;
    explicit Polar(const Mat<T> &k, bool centered = false, const Zc<T> &a = {})
        : K(k), scalar(a), shift(centered) {
        auto d = gram4(k);
        T h{};
        if (shift) {
            h = a.a * a.a + a.b * a.b;
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++)
                    d[i][j] = d[i][j] + a.bar() * k[i][j] + a * k[j][i].bar();
        }
        T s0 = (d[0][0].a + d[1][1].a + d[2][2].a + d[3][3].a) / 2;
        T q = s0 * s0 / 2 - trprod(d, d) / 4;
        if (shift) {
            offset = s0 + h;
            s = offset + h;
            q = q + h * offset;
        } else
            s = offset = s0;
        r = root(q);
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                d[i][j] = -d[i][j];
        neg = product(k, d);
        if (shift)
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++)
                    neg[i][j] = neg[i][j] + a * d[i][j];
    }
    T value(int sign = 1) const {
        T t = sign > 0 ? offset + r : offset - r;
        if (!shift)
            return symmetry(line(neg, K, t));
        auto a = scalar * t;
        return symmetry(line(neg, K, t), &a);
    }
};
template <class T> struct Slice {
    Mat<T> he, hf, ke, kf;
    bool centered = false;
    Zc<T> base, delta;
    Zc<T> component(const T &c) const { return base + delta * c; }
    T marker(const T &c) const {
        auto k = line(ke, kf, c);
        return Polar<T>(k, centered, component(c)).value();
    }
    array<T, 4> coeff() const {
        auto p = gram4(he), t = gram4(hf);
        T b = trprod(p, hf), c = trprod(t, he);
        return {trprod(p, he), b + b + b, c + c + c, trprod(t, hf)};
    }
};
template <class T, class E>
inline Slice<T> evaluate_at(const T &r, const array<E, 640> &b, const array<E, 20> &scalar,
                            bool centered) {
    T v = T(1) + r, u = T(1) - r, vv = v * v, uu = u * u, uv = u * v;
    const T mon[] = {uu * uu, uu * uv, uu * vv, vv * uv, vv * vv};
    Slice<T> s;
    int at = 0;
    for (int block = 0; block < 2; block++)
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++)
                for (int input = 0; input < 2; input++) {
                    if (!block && i > j) {
                        at += 10;
                        continue;
                    }
                    Zc<T> t;
                    for (int k = 0; k < 5; k++) {
                        accumulate_scaled(t.a, b[at++], mon[k]);
                        if (block || i != j)
                            accumulate_scaled(t.b, b[at], mon[k]);
                        at++;
                    }
                    if (!block && i != j)
                        (input ? s.hf : s.he)[j][i] = t.bar();
                    (block ? (input ? s.kf : s.ke) : (input ? s.hf : s.he))[i][j] = std::move(t);
                }
    s.centered = centered;
    if (centered)
        for (int i = 0; i < 2; i++) {
            auto &v = i ? s.delta : s.base;
            for (int k = 0; k < 5; k++) {
                accumulate_scaled(v.a, scalar[10 * i + 2 * k], mon[k]);
                accumulate_scaled(v.b, scalar[10 * i + 2 * k + 1], mon[k]);
            }
        }
    return s;
}
struct FloatFrame {
    // Coefficients of (1-r)^(4-j) (1+r)^j in the two 4x4 blocks.
    array<R, 640> b;
    array<R, 20> scalar;
    bool centered = false;
    explicit FloatFrame(const Frame &f) {
        if (f.cache)
            f.cache->ensure(prec);
        Zc<R> u[8][8];
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                u[i][j] = matrix_coord(f, i, j);
        for (int k = 0; k < 3; k++) {
            Zc<R> O[8][8];
            for (int i = 0; i < 8; i++)
                for (int j = 0; j < 8; j++) {
                    Zc<R> a = k == 2 ? (j < 4 ? u[i][j] : -u[i][j]) : u[i][j ^ 4];
                    if (k == 1)
                        a = j < 4 ? Zc<R>(-a.b, a.a) : Zc<R>(a.b, -a.a);
                    for (int l = 0; l <= i; l++)
                        accum(O[i][l], a, u[l][j].bar());
                }
            for (int i = 0; i < 8; i++) {
                O[i][i].b = R();
                for (int l = 0; l < i; l++)
                    O[l][i] = O[i][l].bar();
            }
            R e = direction_coord(f, true, k), h = direction_coord(f, false, k),
              x = direction_coord(f, false, k + 3);
            int pos = 0;
            for (int m = 0; m < 2; m++)
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++) {
                        auto a = O[i][j], g = O[i][j + 4], d = O[i + 4][j], q = O[i + 4][j + 4];
                        Zc<R> t[3] = {m ? d : a, m ? q - a : g + d, m ? -g : q};
                        Zc<R> r[2][5];
                        for (int l = 0; l < 3; l++) {
                            auto v = t[l] * e, w = t[l] * h;
                            r[0][l] = r[0][l] + v;
                            r[0][l + 2] = r[0][l + 2] + v;
                            r[1][l] = r[1][l] + w;
                            r[1][l + 1] = r[1][l + 1] + t[l] * x;
                            r[1][l + 2] = r[1][l + 2] - w;
                        }
                        for (auto &row : r)
                            for (auto &v : row) {
                                b[pos] = b[pos] + v.a;
                                ++pos;
                                b[pos] = b[pos] + v.b;
                                ++pos;
                            }
                    }
        }
        // H is identically traceless. For K retain its scalar part in
        // a separate row if it dominates all coefficients of K-tr(K)I/4.
        long scale = -2 * prec, other = -2 * prec;
        for (int j = 0; j < 20; j++) {
            R t;
            for (int k = 0; k < 4; k++)
                t = t + b[320 + j + 100 * k];
            t = t / 4;
            scalar[j] = t;
            scale = max(scale, t.top());
            for (int l = 0; l < 16; l++) {
                auto &v = b[320 + 20 * l + j];
                other = max(other, (l % 5 == 0 ? (v - t).top() : v.top()));
            }
        }
        // Keep the scalar apart only when its coefficient exponent
        // exceeds that of the traceless part by at least 16 bits.
        centered = scale >= other + 16;
        if (centered)
            for (int j = 0; j < 20; j++) {
                R t;
                for (int k = 0; k < 4; k++)
                    t = t + b[j + 100 * k];
                t = t / 4;
                for (int k = 0; k < 4; k++) {
                    auto &h = b[j + 100 * k], &v = b[320 + j + 100 * k];
                    h = h - t;
                    v = v - scalar[j];
                }
            }
    }
    template <class T> Slice<T> eval(const T &r) const {
        return evaluate_at(r, b, scalar, centered);
    }
};
static inline pair<J, J> equations(const FloatFrame &f, const R &r, const R &c) {
    auto s = f.eval(J::variable(r, 0));
    J t = J::variable(c, 1);
    return {trace3(line(s.he, s.hf, t)), s.marker(t)};
}
// Return the root of t^3-3t=2h in [3/2,2]. Take the midpoint for
// the fixed number of arithmetic steps. The residual bounds the error
// for the entire ball h because 3t^2-3 >= 15/4 on this interval.
static inline R outer_cubic(const R &h) {
    require_precision(h.finite() && (h + R(1) / 4).sgn() > 0, "cubic rescaling");
    R u = h.mid();
    if (u.sgn() < 0)
        u = R();
    if ((u - R(1)).sgn() > 0)
        u = R(1);
    R t(2);
    for (long n = 1; n < prec; n *= 2) {
        auto t2 = sq(t);
        t = (((t * t2 + u) * 2) / ((t2 - R(1)) * 3)).mid();
    }
    require_precision((t - R(3) / 2).sgn() > 0, "outer cubic center");
    auto err = (t * (sq(t) - R(3)) - h * 2) / 3;
    arb_add_error(t.v, err.v);
    return t;
}
struct Cubic {
    vector<R> real;
    CR upper;
    explicit Cubic(const array<R, 4> &g) {

        // Scale all four coefficients into [-1/8,1/8] using the same power
        // of two. With A>0, z=3*A*t+B satisfies z^3-3*q*z-2*u=0.
        // No division by a small leading term until the final conversion.
        int sign = g[3].sgn();
        require_precision(sign != 0, "cubic leading coefficient");
        long top = max({g[0].top(), g[1].top(), g[2].top(), g[3].top()});
        R scale = R::pow2(-top - 3) * sign;
        R A = g[3] * scale, B = g[2] * scale, C = g[1] * scale, D = g[0] * scale;
        R Ac = A * C, Bd = B * D, Ad = A * D, B2 = sq(B), C2 = sq(C);
        R q = B2 - Ac * 3, u = (B * (Ac * 9 - B2 * 2) - A * Ad * 27) / 2;
        // Use v=-27*A^2*disc/4 instead of subtracting close cubes.
        R disc = B2 * C2 - B2 * Bd * 4 - Ac * C2 * 4 + Ad * (B * C * 18 - Ad * 27);
        R v = -(sq(A) * disc * 27) / 4;
        R alt = sq(u) - q * sq(q);
        if (mag_cmp(arb_radref(alt.v), arb_radref(v.v)) < 0) {
            v = alt;
            disc = -(v * 4) / (sq(A) * 27);
        }
        require_precision(v.sgn() != 0, "cubic discriminant");
        bool negative = arf_sgn(arb_midref(u.v)) < 0;
        R z;
        if (v.sgn() > 0) {
            auto w = root(v);
            auto t = cubert(negative ? u - w : u + w);
            // t + q/t without cancellation, including u=0.
            z = u * 2 / (sq(t) - q + sq(q / t));
        } else {
            auto sqr = root(q);
            R t = outer_cubic((negative ? -u : u) / (q * sqr));
            z = (negative ? -t : t) * sqr;
        }
        R z2 = sq(z), den = A * 3;
        R main = (z - B) / den, center = (-z / 2 - B) / den;
        // Deflate using the outer root. If A is small, substituting B
        // or -2B into the depressed cubic avoids cancellation in the shift.
        auto d0 = z2 + z * B + B2 - q * 3, d1 = z2 - z * B * 2 + B2 * 4 - q * 3;
        if (d0.sgn()) {
            auto y = -(Ad * 9) / d0;
            if (mag_cmp(arb_radref(y.v), arb_radref(main.v)) < 0)
                main = y;
        }
        if (d1.sgn()) {
            auto y = ((Ad - B * C) * 9) / (d1 * 2);
            if (mag_cmp(arb_radref(y.v), arb_radref(center.v)) < 0)
                center = y;
        }
        require_precision((z2 - q).sgn() > 0, "outer cubic derivative");
        R gap = root(disc.absval()) * 3 / ((z2 - q) * 2);
        if (v.sgn() > 0) {
            real.push_back(main);
            upper = CR(center, gap);
        } else if (negative)
            real = {main, center - gap, center + gap};
        else
            real = {center - gap, center + gap, main};
        for (size_t i = 0; i < real.size(); ++i)
            require_precision(real[i].finite() && (!i || arb_lt(real[i - 1].v, real[i].v)),
                              "separate cubic roots");
    }
};
