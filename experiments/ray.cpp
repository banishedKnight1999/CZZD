// Riemannian conjugate gradients on the complex unit sphere. Directional
// curvature and a backtracking safeguard, using a full channel, no samples of errors.
#include <complex>
#include <cmath>
#include <algorithm>
using c = std::complex<double>;
struct V {
    c v[8];
};
double dot(const V &a, const V &b) {
    double z = 0;
    for (int i = 0; i < 8; i++)
        z += (conj(a.v[i]) * b.v[i]).real();
    return z;
}
V mix(const V &x, double a, const V &y, double b) {
    V z;
    for (int i = 0; i < 8; i++)
        z.v[i] = x.v[i] * a + y.v[i] * b;
    return z;
}
V unit(const V &x) {
    return mix(x, 1 / std::sqrt(dot(x, x)), x, 0);
}
void outer(const V &x, const V &y, c *v) {
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            v[8 * i + j] = conj(y.v[i]) * x.v[j];
}
void apply(const c *T, const c *v, c *w) {
    for (int i = 0; i < 64; i++) {
        double s = 0, t = 0;
        for (int j = 0; j < 64; j++) {
            auto a = T[i * 64 + j], b = v[j];
            s += a.real() * b.real() - a.imag() * b.imag();
            t += a.real() * b.imag() + a.imag() * b.real();
        }
        w[i] = c(s, t);
    }
}
V mul(const c *w, const V &x) {
    V z = {};
    for (int j = 0; j < 8; j++)
        for (int i = 0; i < 8; i++)
            z.v[i] += w[8 * j + i] * x.v[j];
    return z;
}
double fg(const c *T, const V &x, V &g, c *w) {
    c v[64];
    outer(x, x, v);
    apply(T, v, w);
    V u = mul(w, x);
    double f = dot(u, x);
    g = mix(u, 4, x, -4 * f);
    return f;
}
extern "C" double best(const c *T, V *xx, int n, int it, double *vals, double *grads) {
    double score = 1e5;
    for (int trial = 0; trial < n; trial++) {
        V x = unit(xx[trial]), g, d, g2, dn, xn;
        c w[64], w2[64], a[64], b[64], e[64];
        double f = fg(T, x, g, w);
        d = mix(x, 0, g, -1);
        for (int j = 0; j < it; j++) {
            double gg = dot(g, g);
            if (gg < 1e-22)
                break;
            double gd = dot(g, d);
            if (gd >= -0.05 * gg || j % 24 == 0) {
                d = mix(g, -1, g, 0);
                gd = -gg;
            }
            double r = sqrt(dot(d, d));
            dn = mix(d, 1 / r, x, 0);
            outer(dn, x, a);
            outer(x, dn, b);
            for (int l = 0; l < 64; l++)
                a[l] += b[l];
            apply(T, a, e);
            double curv = 4 * (dot(dn, mul(w, dn)) - f) + 4 * dot(dn, mul(e, x));
            double h = curv > 0 ? std::min(0.5, -gd / (r * curv)) : 0.3, fn = f;
            int k = 0;
            for (; k < 25; k++) {
                xn = unit(mix(x, 1, dn, h));
                fn = fg(T, xn, g2, w2);
                if (fn <= f + 0.0001 * h * gd / r)
                    break;
                h *= 0.5;
            }
            if (k == 25)
                break;
            double beta = std::max(0., (dot(g2, g2) - dot(g2, g)) / gg);
            d = mix(d, beta, g2, -1);
            d = mix(d, 1, xn, -dot(d, xn));
            g = g2;
            x = xn;
            f = fn;
            std::copy(w2, w2 + 64, w);
        }
        xx[trial] = x;
        vals[trial] = f;
        grads[trial] = std::sqrt(dot(g, g));
        score = std::min(score, f);
    }
    return score;
}
