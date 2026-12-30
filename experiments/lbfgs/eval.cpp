// Phase-sensitive F = ||W - U||_F^2/2. Each column is propagated once in each direction.
#include <algorithm>
#include <cmath>
#include <complex>
#include <cassert>
using C = std::complex<double>;
struct Q {
    double w = 0, x = 0, y = 0, z = 0;
};
struct Layer {
    int loc, mask, d;
    Q q, dq[3];
};
struct Block {
    C v[8][8];
};
static inline double dot(C a, C b) {
    return a.real() * b.real() + a.imag() * b.imag();
}
static inline double real_i(C a, C b) {
    return a.imag() * b.real() - a.real() * b.imag();
}
static inline void local(Block &out, const Block &in, Q q, int mask) {
    C a{q.w, q.z}, b{q.y, q.x};
    for (int l = 0; l < 8; l++)
        if (!(l & mask)) {
            int r = l | mask;
            for (int j = 0; j < 8; j++) {
                C s = in.v[l][j], t = in.v[r][j];
                out.v[l][j] = a * s + b * t;
                out.v[r][j] = std::conj(a) * t - std::conj(b) * s;
            }
        }
}
static inline Q jac(const Block &f, const Block &b, int mask) {
    Q g;
    for (int l = 0; l < 8; l++)
        if (!(l & mask)) {
            int r = l | mask;
            for (int j = 0; j < 8; j++) {
                C s = f.v[l][j], t = f.v[r][j], u = b.v[l][j], v = b.v[r][j];
                g.w += dot(u, s) + dot(v, t);
                g.z += real_i(u, s) - real_i(v, t);
                g.x += real_i(u, t) + real_i(v, s);
                g.y += dot(u, t) - dot(v, s);
            }
        }
    return g;
}
static inline void zz(Block &out, const Block &in, C *phase, bool adj = false) {
    for (int l = 0; l < 8; l++) {
        C a = adj ? std::conj(phase[l]) : phase[l];
        for (int j = 0; j < 8; j++)
            out.v[l][j] = a * in.v[l][j];
    }
}
static inline int sign(int i, int m) {
    return __builtin_popcount(i & m) % 2 ? -1 : 1;
}
extern "C" double cost(const double *x, const C *target, double *grad, C *matrix) {
    Block f[34], b;
    auto I = f[0].v;
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            I[i][j] = double(i == j);
    Layer ls[34];
    C phases[9][8];
    int p0 = 42, h = 0;
    auto one = [&](int m, int k, int d) {
        Layer &t = ls[h];
        t.loc = k;
        t.mask = m;
        t.d = d;
        if (!d)
            t.q = {0.5, -0.5, -0.5, 0.5};
        else {
            double a = cos(x[k]), s = sin(x[k]);
            if (d == 1) {
                if (k == 3) {
                    t.q = {a, 0, 0, s};
                    t.dq[0] = {-s, 0, 0, a};
                } else {
                    t.q = {a, 0, s, 0};
                    t.dq[0] = {-s, 0, a, 0};
                }
            } else {
                double c = cos(x[k + 1]), r = sin(x[k + 1]);
                if (d == 2) {
                    t.q = {a, s * c, s * r, 0};
                    t.dq[0] = {-s, a * c, a * r, 0};
                    t.dq[1] = {0, -s * r, s * c, 0};
                } else {
                    double e = cos(x[k + 2]), y = sin(x[k + 2]);
                    t.q = {a * c, s * e, s * y, a * r};
                    t.dq[0] = {-s * c, a * e, a * y, -s * r};
                    t.dq[1] = {-a * r, 0, 0, a * c};
                    t.dq[2] = {0, -s * y, s * e, 0};
                }
            }
        }
        local(f[h + 1], f[h], t.q, m);
        h++;
    };
    constexpr int koff[] = {24, 26, 28, 30, 32, 34, 37, 38, 39};
    for (int j = 0; j <= 8; j++) {
        if (j) {
            ls[h].loc = p0;
            ls[h].mask = -j;
            int p = 0;
            for (int i = 0; i < 8; i++) {
                p = p0;
                double v = 0;
                if (j != 7 && j != 6)
                    v += sign(i, 6) * x[p++];
                if (j != 3)
                    v += sign(i, 5) * x[p++];
                v += sign(i, 3) * x[p++];
                C z{cos(v), sin(v)};
                if (j == 6 && (i & 2))
                    z = C(0., i & 4 ? 1. : -1.) * z;
                phases[j][i] = z;
            }
            p0 = p;
            zz(f[h + 1], f[h], phases[j]);
            h++;
        }
        if (!j)
            one(4, 0, 3);
        if (j == 3 || j == 5)
            one(4, 0, 0);
        if (j == 8) {
            one(4, 3, 1);
            one(4, 4, 1);
        }
        one(2, 5 + 2 * j, j < 8 ? 2 : 3);
        one(1, koff[j], j < 5 ? 2 : (j == 6 || j == 7 ? 1 : 3));
    }
    assert(p0 == 63 && h == 31);
    double cost = 0.;
    for (int r = 0; r < 8; r++)
        for (int a = 0; a < 8; a++) {
            matrix[8 * r + a] = f[h].v[r][a];
            b.v[r][a] = matrix[8 * r + a] - target[8 * r + a];
            cost += std::norm(b.v[r][a]);
        }
    while (h--) {
        const Layer &t = ls[h];
        if (t.mask > 0) {
            if (t.d) {
                Q g = jac(f[h], b, t.mask);
                for (int i = 0; i < t.d; i++) {
                    Q q = t.dq[i];
                    grad[t.loc + i] = q.w * g.w + q.x * g.x + q.y * g.y + q.z * g.z;
                }
            }
            if (h)
                local(b, b, {t.q.w, -t.q.x, -t.q.y, -t.q.z}, t.mask);
        } else {
            int j = -t.mask;
            double a = 0., c = 0., d = 0.;
            for (int l = 0; l < 8; l++) {
                double u = 0.;
                for (int k = 0; k < 8; k++)
                    u += real_i(b.v[l][k], f[h + 1].v[l][k]);
                a += sign(l, 6) * u;
                c += sign(l, 5) * u;
                d += sign(l, 3) * u;
            }
            int p = t.loc;
            if (j != 6 && j != 7)
                grad[p++] = a;
            if (j != 3)
                grad[p++] = c;
            grad[p] = d;
            zz(b, b, phases[j], true);
        }
    }
    return cost * .5;
}
