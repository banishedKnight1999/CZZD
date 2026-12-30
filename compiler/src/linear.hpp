#pragma once
// Fixed-size real vectors and complex matrices over Arb.
// All operators propagate outward bounds. Pivot ties are free choices.
#include "parity.hpp"
namespace gate {
using C = Zc<R>;
static inline bool zero(const R &x) {
    return arb_is_zero(x.v);
}
static inline bool zero(const C &x) {
    return zero(x.a) && zero(x.b);
}
static inline C simple_prod(const C &x, const C &y) {
    if (zero(x) || zero(y))
        return C();
    if (zero(x.b)) {
        if (arb_is_one(x.a.v))
            return y;
        return y * x.a;
    }
    if (zero(y.b)) {
        if (arb_is_one(y.a.v))
            return x;
        return x * y.a;
    }
    if (zero(x.a))
        return {-x.b * y.b, x.b * y.a};
    if (zero(y.a))
        return {-x.b * y.b, x.a * y.b};
    return x * y;
}
static inline C turn(const C &a, int k) {
    switch (unsigned(k) & 3u) {
    case 1:
        return {-a.b, a.a};
    case 2:
        return -a;
    case 3:
        return {a.b, -a.a};
    default:
        return a;
    }
}
static inline C ii() {
    return C(R(), R(1));
}
static inline C imul(const C &a) {
    return {-a.b, a.a};
}
static inline C imul(const R &a) {
    return {R(), a};
}
static inline R norm2(const C &a) {
    return sq(a.a) + sq(a.b);
}
static inline bool larger(const R &a, const R &b) {
    return arf_cmp(arb_midref(a.v), arb_midref(b.v)) > 0;
}
static inline R power(const R &a) {
    return sq(a);
}
static inline R power(const C &a) {
    return norm2(a);
}
static inline R rt() {
    return root(R(1) / 2);
}
// This predicate is used only to select a recovery formula. If a ball
// overlaps zero a candidate zero-case formula is allowed. Every candidate
// must pass the independent full integer test before it may be returned.
static long ambiguous = 0;
static long decision_bits = 8;
static inline bool nz(const R &a) {
    require_precision(a.finite(), "recovery: nonfinite ball");
    if (a.sgn())
        return true;
    if (arb_is_zero(a.v))
        return false;
    require_precision(a.abs_lt(-max(decision_bits, prec / 64)), "recovery: wide overlap");
    ++ambiguous;
    return false;
}
static inline R posnorm(const R &a) {
    if (!nz(a))
        return R();
    return root(a);
}
static inline C half(const C &z) {
    if (arf_sgn(arb_midref(z.a.v)) < 0) {
        if (!nz(z.b))
            return ii();
        R b = root((R(1) - z.a) / 2) * z.b.sgn();
        return {z.b / (b * 2), b};
    }
    R a = root((R(1) + z.a) / 2);
    return {a, z.b / (a * 2)};
}
static inline C direction(const R &x, const R &y) {
    auto v = sq(x) + sq(y);
    if (!nz(v))
        return C(R(1));
    return C(x, y) / root(v);
}
template <int n, class T = R> struct Vec {
    array<T, n> a;
    Vec() = default;
    Vec(initializer_list<T> l) {
        if (l.size() != n)
            throw runtime_error("vector size");
        copy(l.begin(), l.end(), a.begin());
    }
    T &operator[](int j) { return a[j]; }
    const T &operator[](int j) const { return a[j]; }
    Vec operator+(const Vec &v) const {
        Vec r;
        for (int i = 0; i < n; i++)
            r[i] = a[i] + v[i];
        return r;
    }
    Vec operator-(const Vec &v) const {
        Vec r;
        for (int i = 0; i < n; i++)
            r[i] = a[i] - v[i];
        return r;
    }
    Vec operator-() const {
        Vec r;
        for (int i = 0; i < n; i++)
            r[i] = -a[i];
        return r;
    }
    Vec operator*(const R &v) const {
        Vec r;
        for (int i = 0; i < n; i++)
            r[i] = a[i] * v;
        return r;
    }
    Vec operator/(const R &v) const {
        Vec r;
        for (int i = 0; i < n; i++)
            r[i] = a[i] / v;
        return r;
    }
    R norm2() const {
        R r;
        for (auto &v : a)
            r = r + power(v);
        return r;
    }
    R len() const { return root(norm2()); }
    Vec unit() const { return *this / len(); }
};
template <int n> inline R dot(const Vec<n> &a, const Vec<n> &b) {
    R s;
    for (int i = 0; i < n; i++)
        s = s + a[i] * b[i];
    return s;
}
using V = Vec<3>;
using Q = Vec<4>;
using Col = Vec<4, C>;
static inline V e(int k) {
    V r;
    r[k] = R(1);
    return r;
}
static inline Q eq(int k) {
    Q r;
    r[k] = R(1);
    return r;
}
static inline Q quat(const R &a, const V &v) {
    return {a, v[0], v[1], v[2]};
}
static inline V vec(const Q &q) {
    return {q[1], q[2], q[3]};
}
static inline V cross(const V &a, const V &b) {
    return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]};
}
static inline Q mul(const Q &q, const Q &b) {
    auto x = vec(q), y = vec(b);
    return quat(q[0] * b[0] - dot(x, y), x * b[0] + y * q[0] - cross(x, y));
}
static inline V perp(const V &a) {
    int j = 0;
    for (int k = 1; k < 3; k++)
        if (larger(sq(a[j]), sq(a[k])))
            j = k;
    return cross(a, e(j)).unit();
}
static inline V normal(const V &a, const V &b) {
    auto v = cross(a, b);
    if (nz(v.norm2()))
        return v.unit();
    if (nz(a.norm2()))
        return perp(a);
    return nz(b.norm2()) ? perp(b) : e(0);
}
template <class T, class F> int argmax(int n, F f) {
    T best = f(0);
    int j = 0;
    for (int k = 1; k < n; k++) {
        auto z = f(k);
        if (larger(z, best)) {
            best = z;
            j = k;
        }
    }
    return j;
}
template <int n, class T = C> struct Matrix {
    array<array<T, n>, n> a;
    auto &operator[](int i) { return a[i]; }
    const auto &operator[](int i) const { return a[i]; }
    static Matrix id() {
        Matrix r;
        for (int i = 0; i < n; i++)
            r[i][i] = T(R(1));
        return r;
    }
    Vec<n, T> col(int j) const {
        Vec<n, T> v;
        for (int i = 0; i < n; i++)
            v[i] = a[i][j];
        return v;
    }
    Vec<n, T> row(int j) const {
        Vec<n, T> v;
        for (int i = 0; i < n; i++)
            v[i] = a[j][i];
        return v;
    }
    void set(int j, const Vec<n, T> &v) {
        for (int i = 0; i < n; i++)
            a[i][j] = v[i];
    }
    int pivot() const {
        return argmax<R>(n, [&](int i) { return col(i).norm2(); });
    }
    Matrix operator+(const Matrix &b) const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                l[i][j] = a[i][j] + b[i][j];
        return l;
    }
    Matrix operator-(const Matrix &b) const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                l[i][j] = a[i][j] - b[i][j];
        return l;
    }
    Matrix operator-() const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                l[i][j] = -a[i][j];
        return l;
    }
    Matrix operator*(const Matrix &b) const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int k = 0; k < n; k++) {
                const auto &x = a[i][k];
                if (zero(x))
                    continue;
                for (int j = 0; j < n; j++) {
                    const auto &y = b[k][j];
                    if (zero(y))
                        continue;
                    if constexpr (is_same_v<T, C>) {
                        if (zero(x.a) || zero(x.b) || zero(y.a) || zero(y.b)) {
                            l[i][j] = l[i][j] + simple_prod(x, y);
                            continue;
                        }
                    }
                    accum(l[i][j], x, y);
                }
            }
        return l;
    }
    Vec<n, T> operator*(const Vec<n, T> &b) const {
        Vec<n, T> v;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if (!zero(a[i][j]) && !zero(b[j]))
                    accum(v[i], a[i][j], b[j]);
        return v;
    }
    template <class U> Matrix operator*(const U &v) const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) {
                if (zero(a[i][j]))
                    continue;
                if constexpr (is_same_v<T, C> && is_same_v<U, C>)
                    l[i][j] = simple_prod(a[i][j], v);
                else
                    l[i][j] = a[i][j] * v;
            }
        return l;
    }
    Matrix operator/(long v) const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                l[i][j] = a[i][j] / v;
        return l;
    }
    Matrix rev() const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                l[i][j] = a[j][i];
        return l;
    }
    Matrix conj() const {
        Matrix l;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                l[i][j] = a[i][j].bar();
        return l;
    }
    Matrix dag() const { return rev().conj(); }
    T tr() const {
        T v;
        for (int i = 0; i < n; i++)
            v = v + a[i][i];
        return v;
    }
    Matrix<n - 1, T> remove(int r, int c) const {
        Matrix<n - 1, T> b;
        for (int i = 0; i < n - 1; i++)
            for (int j = 0; j < n - 1; j++)
                b[i][j] = a[i + (i >= r)][j + (j >= c)];
        return b;
    }
    T det() const {
        if constexpr (n == 2)
            return a[0][0] * a[1][1] - a[0][1] * a[1][0];
        else {
            T s;
            for (int j = 0; j < n; j++) {
                T v = a[0][j] * remove(0, j).det();
                s = j % 2 ? s - v : s + v;
            }
            return s;
        }
    }
};
using U = Matrix<2>;
using A = Matrix<4>;
using M3 = Matrix<3, R>;
using M4 = Matrix<4, R>;
static inline U axis(const V &v) {
    U a;
    a[0][0] = C(v[2]);
    a[0][1] = {v[0], -v[1]};
    a[1][0] = {v[0], v[1]};
    a[1][1] = C(-v[2]);
    return a;
}
static inline U pauli(int j) {
    return j == 3 ? U::id() : axis(e(j));
}
static inline V axisof(const U &h) {
    return {(h[0][1].a + h[1][0].a) / 2, (h[1][0].b - h[0][1].b) / 2, (h[0][0].a - h[1][1].a) / 2};
}
static inline U mat(const Q &q) {
    U a;
    a[0][0] = {q[0], q[3]};
    a[0][1] = {q[2], q[1]};
    a[1][0] = {-q[2], q[1]};
    a[1][1] = {q[0], -q[3]};
    return a;
}
static inline Q quatof(const U &a) {
    return {(a[0][0].a + a[1][1].a) / 2, (a[0][1].b + a[1][0].b) / 2, (a[0][1].a - a[1][0].a) / 2,
            (a[0][0].b - a[1][1].b) / 2};
}
static inline U rot(const V &v, const C &z) {
    return mat(quat(z.a, v * z.b));
}
static inline U rot(int j, const C &z) {
    return rot(e(j), z);
}
static inline A kron(const U &a, const U &b) {
    A t;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            t[i][j] = simple_prod(a[i >> 1][j >> 1], b[i & 1][j & 1]);
    return t;
}
static inline U block(const A &h, int r, int s) {
    U a;
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            a[i][j] = h[2 * r + i][2 * s + j];
    return a;
}
static inline A pairrot(const V &a, const V &b, const C &z) {
    return A::id() * z.a + kron(axis(a), axis(b)) * imul(z.b);
}
static inline U basis(const V &v) {
    C a, b;
    if (arf_sgn(arb_midref(v[2].v)) >= 0) {
        R h = root((R(1) + v[2]) / 2);
        a = C(h);
        b = C(v[0], v[1]) / (h * 2);
    } else {
        R h = root((R(1) - v[2]) / 2);
        a = C(v[0], -v[1]) / (h * 2);
        b = C(h);
    }
    U u;
    u[0][0] = a;
    u[0][1] = -b.bar();
    u[1][0] = b;
    u[1][1] = a.bar();
    return u;
}
static inline U rotate_basis(const V &z, const V &x) {
    U w = basis(z);
    auto x0 = axisof(w * pauli(0) * w.dag()), y0 = axisof(w * pauli(1) * w.dag());
    return w * rot(2, half(direction(dot(x, x0), -dot(x, y0))));
}
static inline C ip(const A &a, const A &b) {
    C v;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            v = v + a[i][j].bar() * b[i][j];
    return v / 4;
}
// Pauli strings are signed permutations. Contract their four nonzero entries.
static inline int quarter_turn(int axis, int row) {
    return axis == 1 ? 2 * row - 1 : axis == 2 ? 2 * row : 0;
}
static inline C component(const A &h, int i, int j) {
    int mask = (i < 2 ? 2 : 0) + (j < 2 ? 1 : 0);
    C v;
    for (int k = 0; k < 4; k++)
        v = v + turn(h[k][k ^ mask], -quarter_turn(i, k >> 1) - quarter_turn(j, k & 1));
    return v / 4;
}
static inline A pauli_sandwich(const A &h, int i, int j) {
    int mask = (i < 2 ? 2 : 0) + (j < 2 ? 1 : 0);
    int t[4];
    for (int k = 0; k < 4; k++)
        t[k] = quarter_turn(i, k >> 1) + quarter_turn(j, k & 1);
    A v;
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++)
            v[a][b] = turn(h[a ^ mask][b ^ mask], t[a] - t[b]);
    return v;
}
static inline V local(const A &h, bool first = true) {
    V r;
    for (int j = 0; j < 3; j++)
        r[j] = (first ? component(h, j, 3) : component(h, 3, j)).a;
    return r;
}
static inline M3 corr(const A &h, bool imag = false) {
    M3 t;
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            auto c = component(h, i, j);
            t[i][j] = imag ? c.b : c.a;
        }
    return t;
}
static inline V kernel(const M3 &m) {
    array<V, 3> a;
    for (int i = 0; i < 3; i++)
        a[i] = cross(m.row((i + 1) % 3), m.row((i + 2) % 3));
    return a[argmax<R>(3, [&](int i) { return a[i].norm2(); })];
}
static inline A skew(int i, bool first = false) {
    auto t = (i == 0 ? pauli(2) : i == 1 ? U::id() * ii() : -pauli(0));
    return first ? kron(t, pauli(1)) : kron(pauli(1), t);
}
static inline M3 exterior(const A &T, bool opposite) {
    M3 m;
    for (int i = 0; i < 3; i++) {
        auto h = T.rev() * skew(i, opposite) * T;
        for (int j = 0; j < 3; j++) {
            C z = turn(component(h, 1, j == 0 ? 2 : j == 1 ? 3 : 0), -j);
            m[i][j] = opposite ? z.b : z.a;
        }
    }
    return m;
}
} // namespace gate
