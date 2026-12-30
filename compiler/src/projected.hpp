#pragma once
#include "balls.hpp"
// Evaluate the SAME rational Cayley map with enclosing balls. The integer
// input and the eight chart signs are fixed throughout a compilation.
// Powers of two chosen below only rescale the two axis coordinates.
static inline R aligned(const R &v, long shift = 0) {
    R r;
    arb_set_round(r.v, v.v, prec);
    if (shift)
        arb_mul_2exp_si(r.v, r.v, shift);
    return r;
}
static inline R unscaled(const Z &n) {
    R r;
    fmpz_t t;
    fmpz_init(t);
    fmpz_set_mpz(t, n.get_mpz_t());
    arb_set_fmpz(r.v, t);
    fmpz_clear(t);
    return r;
}
struct ProxyBalls {
    CayleyData dat;
    CR U[8][8];
    R D;
    array<R, 3> e;
    array<R, 6> h;
    long expD = 0, expE = 0, expH = 0;
    int axis = -1;
    long requested = 0, peak = 0, builds = 0;
    explicit ProxyBalls(CayleyData t) : dat(std::move(t)) {}
    static CR from(const G &v) { return {R::from(v.a), R::from(v.b)}; }
    void compute() {
        // Solve X Z = M^*, with X accretive. Its leading principal
        // blocks are invertible. Reuse every reciprocal and every pivot.
        CR t[8][16], inv[8], det(R(1));
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++) {
                t[i][j] = from(dat.X[i][j]);
                t[i][8 + j] = from(dat.m[j][i]).bar();
            }
        for (int k = 0; k < 8; k++) {
            auto &v = t[k][k];
            R d = sq(v.a) + sq(v.b);
            require_precision(d.sgn() > 0, "Cayley pivot");
            inv[k] = v.bar() / d;
            det = det * v;
            for (int i = k + 1; i < 8; i++) {
                CR c = t[i][k] * inv[k];
                for (int j = k + 1; j < 16; j++)
                    subtract(t[i][j], c, t[k][j]);
            }
        }
        for (int i = 7; i >= 0; i--)
            for (int j = 8; j < 16; j++) {
                for (int k = i + 1; k < 8; k++)
                    subtract(t[i][j], t[i][k], t[k][j]);
                t[i][j] = t[i][j] * inv[i];
            }
        D = sq(det.a) + sq(det.b);
        require_precision(D.sgn() > 0, "Cayley determinant");
        CR phase = (det * det) * (R(dat.sign) / D);
        for (int i = 0; i < 8; i++) {
            CR row[8];
            for (int k = 0; k < 8; k++)
                row[k] = from(dat.m[i][k]);
            for (int j = 0; j < 8; j++) {
                CR v;
                for (int k = 0; k < 8; k++)
                    accum(v, row[k], t[k][j + 8]);
                v = v * R(2 * dat.signs[i]);
                if (i == j)
                    v.a = v.a - R(dat.signs[i]);
                U[i][j] = j == 7 ? v * phase : v;
            }
        }
        // Work directly with the unitary, so both traces use the same
        // denominator. Restore D^2 and D^4 for the original integer axes.
        array<R, 3> x{}, z{};
        for (int k = 0; k < 3; k++)
            for (int i = 0; i < 8; i++)
                for (int j = 0; j < 8; j++) {
                    CR a = k == 2 ? (j < 4 ? U[i][j] : -U[i][j]) : U[i][j ^ 4];
                    if (k == 1)
                        a = j < 4 ? CR(-a.b, a.a) : CR(a.b, -a.a);
                    auto &b = U[i ^ 4][j];
                    accum(x[k], a.a, b.a);
                    accum(x[k], a.b, b.b);
                    auto &c = U[i][j];
                    if (i < 4) {
                        accum(z[k], a.a, c.a);
                        accum(z[k], a.b, c.b);
                    } else {
                        subtract(z[k], a.a, c.a);
                        subtract(z[k], a.b, c.b);
                    }
                }
        R d2 = sq(D);
        for (int k = 0; k < 3; k++) {
            x[k] = x[k] * d2;
            z[k] = z[k] * d2;
        }
        for (int j = 0; j < 3; j++)
            e[j] = x[(j + 1) % 3] * z[(j + 2) % 3] - x[(j + 2) % 3] * z[(j + 1) % 3];
        if (axis < 0) {
            int j = 0;
            for (int k = 1; k < 3; k++)
                if (arf_cmpabs(arb_midref(e[k].v), arb_midref(e[j].v)) > 0)
                    j = k;
            for (auto &v : e)
                require_precision(arb_gt((e[j].absval() * 2).v, v.absval().v), "transverse chart");
            axis = j;
        }
        h = transverse(x, z, axis);
    }
    template <class Arr> static long norm_exp(const Arr &a) {
        long b = 0;
        for (const auto &v : a)
            b = max(b, v.top());
        bool large = false;
        for (const auto &v : a)
            large |= arb_gt(v.absval().v, R::pow2(b - 2).v);
        require_precision(large, "frame scale");
        return b;
    }
    void ensure(long goal) {
        if (requested >= goal)
            return;

        long saved = prec;
        long target = max(goal, requested + requested / 4);
        long n = max(peak, target + 64);
        if (expD)
            n = max(n, target + 64 + max({0L, 2 * expD - expH, 4 * expD - expE}));
        for (;;) {
            if (n <= 0 || n > numeric_limits<long>::max() / 64)
                throw overflow_error("Cayley precision");
            peak = prec = n;
            builds++;
            try {
                compute();
                long da = expD ? expD : D.top(), de = expE ? expE : norm_exp(e),
                     dh = expH ? expH : norm_exp(h);
                require_precision(D.rad_lt(da - target - 6), "Cayley scaling");
                for (auto &row : U)
                    for (auto &z : row)
                        require_precision(z.a.rad_lt(-target - 6) && z.b.rad_lt(-target - 6),
                                          "Cayley image");
                for (auto &z : e)
                    require_precision(z.rad_lt(de - target - 6), "input plane");
                for (auto &z : h)
                    require_precision(z.rad_lt(dh - target - 6), "input coordinate");

                expD = da;
                expE = de;
                expH = dh;
                requested = target;
                prec = saved;
                return;
            } catch (Tighten) {
                n += max(64L, n / 2);
            }
        }
    }
};
static inline R direction_coord(const Frame &f, bool first, int i) {
    if (f.cache) {
        auto &c = *f.cache;
        return first ? aligned(c.e[i], -c.expE) : aligned(c.h[i], -c.expH);
    }
    return R::from(first ? f.e[i] : f.h[i], -(long)width(f.e));
}
static inline CR matrix_coord(const Frame &f, int i, int j) {
    if (f.cache) {
        auto &z = f.cache->U[i][j];
        return {aligned(z.a), aligned(z.b)};
    }
    return {R::from(f.u[i][j].a, -f.bits), R::from(f.u[i][j].b, -f.bits)};
}
static Proxy compact_proxy(const M &grid, long p) {
    Proxy out{};
    auto b = std::make_shared<ProxyBalls>(cayley_inputs(grid, p));
    b->ensure(max(256L, p + 224));
    out.f.cache = b;
    out.f.bits = b->expD;
    return out;
}
static void confirm_cache(const M &grid, long p, const ProxyBalls &b) {
    // Audit only. Multiply each enclosure by the exact denominator
    // before testing membership of the unrounded Gaussian integer.
    auto a = make_proxy(grid, p);
    long saved = prec;
    prec = b.peak + 32;
    auto d = unscaled(a.d);
    if (!arb_contains(b.D.v, d.v))
        throw runtime_error("determinant miss");
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++) {
            auto t = b.U[i][j] * d;
            const auto &z = a.U[i][j];
            if (!arb_contains(t.a.v, unscaled(z.a).v) || !arb_contains(t.b.v, unscaled(z.b).v))
                throw runtime_error("Cayley enclosure miss");
        }
    // Recover unaligned components independently for this check.
    array<Z, 3> x{}, z{};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 8; j++)
            for (int k = 0; k < 8; k++) {
                G l = i == 2 ? (k < 4 ? a.U[j][k] : -a.U[j][k]) : a.U[j][k ^ 4];
                if (i == 1)
                    l = l * G(0, k < 4 ? 1 : -1);
                x[i] += (l * a.U[j ^ 4][k].bar()).a;
                z[i] += (l * a.U[j][k].bar()).a * (j < 4 ? 1 : -1);
            }
    auto h = transverse(x, z, b.axis);
    for (int i = 0; i < 3; i++) {
        Z e = x[(i + 1) % 3] * z[(i + 2) % 3] - x[(i + 2) % 3] * z[(i + 1) % 3];
        if (!arb_contains(b.e[i].v, unscaled(e).v))
            throw runtime_error("trace plane miss");
    }
    for (int i = 0; i < 6; i++)
        if (!arb_contains(b.h[i].v, unscaled(h[i]).v))
            throw runtime_error("direction miss");
    prec = saved;
}
