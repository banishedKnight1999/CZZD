#pragma once
#include <flint/arb.h>
#include <flint/arf.h>
#include <flint/fmpz.h>
#include <gmpxx.h>
#include <array>
#include <vector>
#include <cmath>
#include <stdexcept>
#include <iostream>
#include <limits>
using namespace std;
using Rat = mpq_class;
static long prec = 128;

struct Tighten {
    const char *why;
};
static inline void require_precision(bool ok, const char *msg) {
    if (!ok)
        throw Tighten{msg};
}
struct R {
    arb_t v;
    R() { arb_init(v); }
    R(long a) {
        arb_init(v);
        arb_set_si(v, a);
    }
    R(const R &a) {
        arb_init(v);
        arb_set(v, a.v);
    }
    R(R &&a) noexcept {
        arb_init(v);
        arb_swap(v, a.v);
    }
    R &operator=(const R &a) {
        if (this != &a)
            arb_set(v, a.v);
        return *this;
    }
    R &operator=(R &&a) noexcept {
        if (this != &a)
            arb_swap(v, a.v);
        return *this;
    }
    ~R() { arb_clear(v); }
    static R from(const Z &a, long shift = 0) {
        R r;
        fmpz_t t;
        fmpz_init(t);
        fmpz_set_mpz(t, a.get_mpz_t());
        arb_set_round_fmpz(r.v, t, prec);
        fmpz_clear(t);
        if (shift)
            arb_mul_2exp_si(r.v, r.v, shift);
        return r;
    }
    static R dyad(const Rat &a) {
        auto &d = a.get_den();
        if (mpz_popcount(d.get_mpz_t()) != 1)
            throw runtime_error("expected dyadic");
        return from(a.get_num(), 1 - (long)mpz_sizeinbase(d.get_mpz_t(), 2));
    }
    static R pow2(long exp) {
        R r(1);
        arb_mul_2exp_si(r.v, r.v, exp);
        return r;
    }
    Z roundbits(long n) const {
        require_precision(finite(), "finite center");
        arf_t t;
        arf_init(t);
        arf_mul_2exp_si(t, arb_midref(v), n);
        Z z;
        fmpz_t f;
        fmpz_init(f);
        arf_get_fmpz(f, t, ARF_RND_NEAR);
        fmpz_get_mpz(z.get_mpz_t(), f);
        fmpz_clear(f);
        arf_clear(t);
        return z;
    }
    long top() const {
        require_precision(finite(), "finite exponent");
        if (arb_is_zero(v))
            return -(2 * prec);
        mag_t m;
        mag_init(m);
        arb_get_mag(m, v);
        long e = fmpz_get_si(MAG_EXPREF(m));
        mag_clear(m);
        return e;
    }
    int sgn() const { return arb_is_positive(v) ? 1 : arb_is_negative(v) ? -1 : 0; }
    bool finite() const { return arb_is_finite(v); }
    R mid() const {
        R t;
        arb_get_mid_arb(t.v, v);
        return t;
    }
    R with_error(long e) const {
        R t(*this);
        arb_add_error_2exp_si(t.v, e);
        return t;
    }
    bool rad_lt(long e) const { return finite() && mag_cmp_2exp_si(arb_radref(v), e) < 0; }
    bool abs_lt(long e) const { return finite() && arb_lt(absval().v, pow2(e).v); }
    R absval() const {
        R a;
        arb_abs(a.v, v);
        return a;
    }
    R operator-() const {
        R a;
        arb_neg(a.v, v);
        return a;
    }
    void show() const {
        arb_printn(v, 12, 0);
        cout << " ";
    }
    friend R operator+(const R &a, const R &b) {
        R t;
        arb_add(t.v, a.v, b.v, prec);
        return t;
    }
    friend R operator-(const R &a, const R &b) {
        R t;
        arb_sub(t.v, a.v, b.v, prec);
        return t;
    }
    friend R operator*(const R &a, const R &b) {
        R t;
        arb_mul(t.v, a.v, b.v, prec);
        return t;
    }
    friend R operator/(const R &a, const R &b) {
        R t;
        arb_div(t.v, a.v, b.v, prec);
        return t;
    }
    friend R operator/(const R &a, long d) {
        R t;
        arb_div_si(t.v, a.v, d, prec);
        return t;
    }
    friend R operator*(const R &a, long d) {
        R t;
        arb_mul_si(t.v, a.v, d, prec);
        return t;
    }
};
template <class T> static inline void accum(T &y, const T &a, const T &b) {
    y = y + a * b;
}
static inline void accum(R &y, const R &a, const R &b) {
    arb_addmul(y.v, a.v, b.v, prec);
}
static inline void subtract(R &y, const R &a, const R &b) {
    arb_submul(y.v, a.v, b.v, prec);
}
template <class T> static inline void subtract(T &y, const T &a, const T &b) {
    y = y - a * b;
}
static inline R sq(const R &a) {
    R t;
    arb_sqr(t.v, a.v, prec);
    return t;
}
static inline R root(const R &a) {
    require_precision(a.sgn() > 0, "positive radicand");
    R t;
    arb_sqrt(t.v, a.v, prec);
    return t;
}
static inline R cubert(const R &a) {
    require_precision(a.sgn() != 0, "nonzero cube");
    R t;
    arb_root_ui(t.v, a.absval().v, 3, prec);
    return a.sgn() > 0 ? t : -t;
}
static inline R hull(const R &a, const R &b) {
    R t;
    arb_union(t.v, a.v, b.v, prec);
    return t;
}
static inline R intersect(const R &a, const R &b) {
    R t;
    if (!arb_intersection(t.v, a.v, b.v, prec))
        throw runtime_error("disjoint root enclosures");
    return t;
}
// Zc<T> represents matrix entries. Its sign reversal of i never conjugates
// a formal input coordinate, even when T itself is a complex root or a jet.
template <class T> struct Zc {
    T a, b;
    Zc() = default;
    Zc(const T &x) : a(x), b() {}
    Zc(T x, T y) : a(std::move(x)), b(std::move(y)) {}
    Zc bar() const { return Zc(a, -b); }
    Zc operator-() const { return Zc(-a, -b); }
    friend Zc operator+(const Zc &x, const Zc &y) { return Zc(x.a + y.a, x.b + y.b); }
    friend Zc operator-(const Zc &x, const Zc &y) { return Zc(x.a - y.a, x.b - y.b); }
    friend Zc operator*(const Zc &x, const Zc &y) {
        return Zc(x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a);
    }
    friend Zc operator*(const Zc &x, const T &y) { return Zc(x.a * y, x.b * y); }
    friend Zc operator/(const Zc &x, const T &y) { return Zc(x.a / y, x.b / y); }
    friend Zc operator/(const Zc &x, long n) { return Zc(x.a / n, x.b / n); }
    friend Zc operator/(const Zc &x, const Zc &y) {
        return (x * y.bar()) / (y.a * y.a + y.b * y.b);
    }
};
using CR = Zc<R>;
static inline void accum(CR &y, const CR &a, const CR &b) {
    accum(y.a, a.a, b.a);
    subtract(y.a, a.b, b.b);
    accum(y.b, a.a, b.b);
    accum(y.b, a.b, b.a);
}
static inline void subtract(CR &y, const CR &a, const CR &b) {
    subtract(y.a, a.a, b.a);
    accum(y.a, a.b, b.b);
    subtract(y.b, a.a, b.b);
    subtract(y.b, a.b, b.a);
}
static CR root(const CR &q) {
    // Choose the stable chart. For complex cubic roots both signs are used.
    R n = root(sq(q.a) + sq(q.b));
    if (arf_sgn(arb_midref(q.a.v)) < 0) {
        R y = root((n - q.a) / 2);
        return {q.b / (y * 2), y};
    }
    R x = root((n + q.a) / 2);
    return {x, q.b / (x * 2)};
}
template <class T, int N> struct Jet {
    T a;
    array<T, N> d;
    Jet() = default;
    Jet(const T &x) : a(x), d{} {}
    static Jet variable(const T &x, int k) {
        Jet y(x);
        y.d[k] = T(1);
        return y;
    }
    Jet operator-() const {
        Jet r(-a);
        for (int i = 0; i < N; i++)
            r.d[i] = -d[i];
        return r;
    }
    friend Jet operator+(const Jet &x, const Jet &y) {
        Jet r(x.a + y.a);
        for (int i = 0; i < N; i++)
            r.d[i] = x.d[i] + y.d[i];
        return r;
    }
    friend Jet operator-(const Jet &x, const Jet &y) {
        Jet r(x.a - y.a);
        for (int i = 0; i < N; i++)
            r.d[i] = x.d[i] - y.d[i];
        return r;
    }
    friend Jet operator*(const Jet &x, const Jet &y) {
        Jet r(x.a * y.a);
        for (int i = 0; i < N; i++)
            r.d[i] = x.d[i] * y.a + x.a * y.d[i];
        return r;
    }
    friend Jet operator/(const Jet &x, long n) {
        Jet r(x.a / n);
        for (int i = 0; i < N; i++)
            r.d[i] = x.d[i] / n;
        return r;
    }
    friend Jet root(const Jet &x) {
        Jet r(root(x.a));
        const T t = r.a + r.a;
        for (int i = 0; i < N; i++)
            r.d[i] = x.d[i] / t;
        return r;
    }
};
using J = Jet<R, 2>;
using D1 = Jet<R, 1>;
using DJ = Jet<CR, 1>;

template <class T, int n>
static inline void accum(Jet<T, n> &y, const Jet<T, n> &a, const Jet<T, n> &b) {
    accum(y.a, a.a, b.a);
    for (int j = 0; j < n; j++) {
        accum(y.d[j], a.d[j], b.a);
        accum(y.d[j], a.a, b.d[j]);
    }
}
template <class T, int n>
static inline void subtract(Jet<T, n> &y, const Jet<T, n> &a, const Jet<T, n> &b) {
    subtract(y.a, a.a, b.a);
    for (int j = 0; j < n; j++) {
        subtract(y.d[j], a.d[j], b.a);
        subtract(y.d[j], a.a, b.d[j]);
    }
}
template <class T> static inline void accumulate_scaled(T &z, const R &a, const T &v) {
    z = z + T(a) * v;
}
template <int n>
static inline void accumulate_scaled(Jet<R, n> &z, const R &a, const Jet<R, n> &v) {
    accum(z.a, a, v.a);
    // FloatFrame evaluates a polynomial in r, whose jet has only component 0.
    accum(z.d[0], a, v.d[0]);
}
static inline void accumulate_scaled(R &z, const R &a, const R &v) {
    accum(z, a, v);
}
