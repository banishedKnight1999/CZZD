#pragma once
#include "output.hpp"
// Native CZZD stream. The verifier below uses Gaussian integers and
// rebuilds the eight columns. It never reads the recovery matrices.
namespace wire {
using I4 = array<Z, 4>;
struct Packet {
    long p;
    bool minus = false;
    vector<Z> v;
};
static I4 mul(const I4 &q, const I4 &r) {
    auto &[a, x, y, z] = q;
    auto &[b, u, v, w] = r;
    return {a * b - x * u - y * v - z * w, a * u + b * x - y * w + z * v,
            a * v + b * y - z * u + x * w, a * w + b * z - x * v + y * u};
}
static Z grid_round(const Z &x, const Z &m, const Z &d, const Z &N) {
    if (x == 0)
        return 0;
    Z u = N * abs(x), a = u * u * d;
    Z k = (sqrt(a) - u * m) / (d - m * m);
    Z j = 2 * k + 1, t = 2 * u - j * m;
    if (t >= 0 && t * t >= j * j * d)
        ++k;
    if (k > N)
        throw runtime_error("sphere chart out of range");
    return x < 0 ? Z(-k) : k;
}
static Packet encode(const gate::Word &w, long p) {
    const long h = p + 28;
    auto snap = [&](const R &x) {
        require_precision(x.mid().abs_lt(1), "gate coordinate outside [-2,2]");
        return x.roundbits(h);
    };
    Packet msg{p, false, {}};
    Z n = (Z(1) << (p + 8)) - 1;
    auto push = [&](vector<Z> r) {
        if (r.front() < 0) {
            msg.minus = !msg.minus;
            for (auto &v : r)
                v = -v;
        }
        Z d = 0;
        for (auto &v : r)
            d += v * v;
        require_precision(d > 0, "empty direction");
        for (size_t j = 1; j < r.size(); j++)
            msg.v.push_back(grid_round(r[j], r[0], d, n));
    };
    auto point = [&](int j, int k) {
        auto q = gate::quatof(w.K[j][k]);
        I4 r;
        for (int i = 0; i < 4; i++)
            r[i] = snap(q[i]);
        return r;
    };
    auto push4 = [&](const I4 &v) { push({v[0], v[1], v[2], v[3]}); };
    push4(point(0, 0));
    auto [s, x, y, z] = point(8, 0);
    Z a = s, b = z;
    if (x * x + y * y > s * s + z * z) {
        a = y;
        b = -x;
    }
    push({a - b, a + b});
    push({s * a + z * b, y * a - x * b});
    for (int j = 1; j <= 2; j++) {
        int stop = j == 1 ? 8 : 5;
        I4 carry{1, 0, 0, 0};
        for (int k = 0; k < stop; k++) {
            I4 t = mul(point(k, j), carry);
            Z c = t[0], d = t[3];
            if (c == 0 && d == 0)
                c = 1;
            carry = {c, 0, 0, d};
            auto v = mul({c, 0, 0, -d}, t);
            if (v[3] != 0)
                throw runtime_error("gauge");
            push({v[0], v[1], v[2]});
        }
        push4(mul(point(stop, j), carry));
    }
    for (int k : {6, 7}) {
        auto r = point(k, 2);
        push({r[0], r[2]});
    }
    push4(point(8, 2));
    for (int k = 0; k < 8; k++)
        for (int j = 0; j < 3; j++) {
            if ((k == 2 && j == 1) || ((k == 5 || k == 6) && j == 0))
                continue;
            auto &z = w.B[k][j];
            push({snap(z.a), snap(z.b)});
        }
    if (msg.v.size() != 63)
        throw runtime_error("field count");
    return msg;
}
static string stream(const Packet &m) {
    long w = m.p + 9;
    string z = Z(m.p).get_str(2);
    string s = string(z.size() - 1, '0') + z + (m.minus ? "1" : "0");
    Z mod = Z(1) << w;
    for (auto &k : m.v) {
        Z t = k;
        if (t < 0)
            t += mod;
        string a = t.get_str(2);
        s += string(w - a.size(), '0') + a;
    }
    if (s.size() != size_t(63 * m.p + 569 + 2 * (lg(Z(m.p)) - 1)))
        throw runtime_error("gamma code");
    return s;
}
static Packet decode(const string &s) {
    // Read the logical gamma-prefixed stream itself. The verifier never
    // relies on an in-memory parameter array left over from encoding.
    size_t k = s.find('1');
    if (k == string::npos || k >= numeric_limits<long>::digits || 2 * k + 2 > s.size() ||
        s.find_first_not_of("01") != string::npos)
        throw runtime_error("bad header");
    Z q(s.substr(k, k + 1), 2);
    long p = q.get_si();
    if (p < 1 || p > numeric_limits<long>::max() / 128 || s.size() != size_t(63 * p + 569 + 2 * k))
        throw runtime_error("bad gamma length");
    Packet out{p, s[2 * k + 1] == '1', {}};
    long w = p + 9;
    Z mod = Z(1) << w;
    for (size_t j = 2 * k + 2; j < s.size(); j += w) {
        Z z(s.substr(j, w), 2);
        if (s[j] == '1')
            z -= mod;
        out.v.push_back(std::move(z));
    }
    if (out.v.size() != 63)
        throw runtime_error("bad field count");
    return out;
}
struct Validation {
    Z steps;
    long bits;
    bool accepted;
    long precision;
    bool boundary;
};
#if defined(__SIZEOF_INT128__) && __SIZEOF_LONG__ == 8
// With 61 fraction bits all four products of a row update fit in a
// signed 128-bit accumulator. Each decoded factor has norm one, hence
// before truncation a matrix entry has modulus < 1+1024*2^-61.
struct SmallMatrix {
    using Wide = __int128;
    struct Z2 {
        long x, y;
    };
    Z2 v[8][8]{};
    SmallMatrix() {
        for (int k = 0; k < 8; k++)
            v[k][k].x = 1L << 61;
    }
    static long trim(Wide a) { return static_cast<long>(a / (Wide(1) << 61)); }
    void one(int mask, const I4 &u) {
        Wide a = u[0].get_si(), x = u[1].get_si(), y = u[2].get_si(), z = u[3].get_si();
        for (int i = 0; i < 8; i++)
            if (!(i & mask))
                for (int j = 0; j < 8; j++) {
                    auto &t = v[i][j], &s = v[i | mask][j];
                    auto [l, m] = t;
                    auto [n, p] = s;
                    t = {trim(a * l - z * m + y * n - x * p), trim(a * m + z * l + y * p + x * n)};
                    s = {trim(-y * l - x * m + a * n + z * p),
                         trim(-y * m + x * l + a * p - z * n)};
                }
    }
    void pair(int mask, const I4 &u) {
        Wide a = u[0].get_si(), b = u[1].get_si();
        for (int i = 0; i < 8; i++) {
            Wide x = __builtin_parity(i & mask) ? -b : b;
            for (auto &z : v[i])
                z = {trim(a * z.x - x * z.y), trim(a * z.y + x * z.x)};
        }
    }
    void fixed() {
        for (int i : {2, 3, 6, 7})
            for (auto &z : v[i])
                z = i & 4 ? Z2{-z.y, z.x} : Z2{z.y, -z.x};
    }
    void negate() {
        for (auto &r : v)
            for (auto &z : r)
                z = {-z.x, -z.y};
    }
    void write(M &h) {
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                h[i][j] = G(v[i][j].x, v[i][j].y);
    }
};
#define SMALL_MATRIX(op)                                                                           \
    if (frac == 61) {                                                                              \
        small.op;                                                                                  \
        return;                                                                                    \
    }
#else
#define SMALL_MATRIX(op)
#endif
// Same logical verifier, with either exact Gaussian numerators (frac=0)
// or truncation to a dyadic grid after each factor.  An ambiguous ceiling
// is resolved exactly. The returned integer certificate is unchanged.
static Validation verify_once(const Packet &m, const M &grid, long frac) {
    const long p = m.p;
    M h;
#if defined(__SIZEOF_INT128__) && __SIZEOF_LONG__ == 8
    SmallMatrix small;
#endif
    for (int j = 0; j < 8; j++)
        h[j][j] = G(Z(1) << frac);
    Z N = (Z(1) << (p + 8)) - 1, N2 = N * N, den = 1;
    auto reduce = [&](G &g) {
        mpz_tdiv_q_2exp(g.a.get_mpz_t(), g.a.get_mpz_t(), frac);
        mpz_tdiv_q_2exp(g.b.get_mpz_t(), g.b.get_mpz_t(), frac);
    };
    auto one = [&](int mask, const I4 &v) {
        SMALL_MATRIX(one(mask, v))
        auto &[s, x, y, z] = v;
        G a(s, z), b(y, x), c(-y, x), d(s, -z);
        for (int i = 0; i < 8; i++)
            if (!(i & mask)) {
                for (int j = 0; j < 8; j++) {
                    auto &u = h[i][j];
                    auto &w = h[i | mask][j];
                    G v = a * u + b * w;
                    w = c * u + d * w;
                    u = std::move(v);
                    if (frac) {
                        reduce(u);
                        reduce(w);
                    }
                }
            }
    };
    auto fixed = [&]() {
        SMALL_MATRIX(fixed())
        for (int i : {2, 3, 6, 7})
            for (auto &z : h[i])
                z = i & 4 ? G(-z.b, z.a) : G(z.b, -z.a);
    };
    auto act = [&](int k, int field, const string &kind) {
        Z u = 0;
        I4 v{};
        for (int j = 0; j < (int)kind.size(); j++) {
            const Z &t = m.v[field + j];
            if (abs(t) > N)
                throw runtime_error("reserved coding");
            u += t * t;
            v[kind[j] == 'Z' ? 3 : kind[j] == 'Y' ? 2 : 1] = 2 * N * t;
        }
        v[0] = N2 - u;
        if (field == 0 && m.minus)
            for (auto &r : v)
                r = -r;
        if (frac) {
            if (!u) {
                if (v[0] < 0) {
                    SMALL_MATRIX(negate()) for (auto &row : h) for (auto &x : row) x = -x;
                }
                return;
            }
            Z d = N2 + u;
            for (auto &x : v)
                if (x != 0) {
                    x <<= frac;
                    mpz_tdiv_q(x.get_mpz_t(), x.get_mpz_t(), d.get_mpz_t());
                }
        } else
            den *= N2 + u;
        if (kind != "P") {
            one(k, v);
            return;
        }
        SMALL_MATRIX(pair(k, v))
        G pos(v[0], v[1]), neg = pos.bar();
        for (int i = 0; i < 8; i++) {
            auto &z = __builtin_parity(i & k) ? neg : pos;
            for (auto &a : h[i]) {
                a = z * a;
                if (frac)
                    reduce(a);
            }
        }
    };
    int field = 42;
    int q3[] = {24, 26, 28, 30, 32, 34, 37, 38, 39};
    for (int j = 0; j <= 8; j++) {
        if (j)
            for (int k : {6, 5, 3}) {
                if ((j == 3 && k == 5) || (j == 7 && k == 6))
                    continue;
                if (j == 6 && k == 6)
                    fixed();
                else
                    act(k, field++, "P");
            }
        if (!j)
            act(4, 0, "XYZ");
        if (j == 3 || j == 5) {
            if (frac) {
                Z v = Z(1) << (frac - 1);
                one(4, {v, -v, -v, v});
            } else {
                one(4, {1, -1, -1, 1});
                den *= 2;
            }
        }
        if (j == 8) {
            act(4, 3, "Z");
            act(4, 4, "Y");
        }
        act(2, 5 + 2 * j, j < 8 ? "XY" : "XYZ");
        act(1, q3[j], j < 5 ? "XY" : (j == 6 || j == 7 ? "Y" : "XYZ"));
    }
    if (field != 63)
        throw runtime_error("wrong schedule");
    if (frac) {
        // Each quaternion or unit circle is truncated to < 2 units per
        // operator, the product to < sqrt(128) units in Frobenius norm.
        // After at most 45 factors the aggregate is below 1024 units.
#if defined(__SIZEOF_INT128__) && __SIZEOF_LONG__ == 8
        if (frac == 61)
            small.write(h);
#endif
        const long q = max(frac, p + 44);
        Z sum = 0, scale = Z(1) << (q - p - 44), lift = Z(1) << (q - frac);
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                sum += (h[i][j].mul(lift) - grid[i][j].mul(scale)).norm();
        Z root = sqrt(sum), lo = root - 1024 * lift, hi = root + 1024 * lift + 1;
        if (lo < 0)
            lo = 0;
        long sh = q - p - 17;
        mpz_cdiv_q_2exp(lo.get_mpz_t(), lo.get_mpz_t(), sh);
        mpz_cdiv_q_2exp(hi.get_mpz_t(), hi.get_mpz_t(), sh);
        bool ok = 1000 * ((hi << 27) + 140) < (Z(263) << 44);
        return {hi, 0, ok, frac, lo != hi};
    }
    if (lg(den) > 84 * p + 758)
        throw runtime_error("matrix denominator too large");
    if (getenv("PARITY_AUDIT")) {
        M gram = ::mul(adj(h), h);
        Z sq = den * den;
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                if (gram[i][j] != (i == j ? G(sq) : G()))
                    throw runtime_error("decoded Gram invariant");
        if (det(h) != G(sq * sq * sq * sq))
            throw runtime_error("decoded determinant invariant");
    }
    Z sum = 0, scale = Z(1) << (p + 44);
    for (int i = 0; i < 8; i++)
        for (int j = 0; j < 8; j++)
            sum += (h[i][j].mul(scale) - grid[i][j].mul(den)).norm();
    Z unit = den << 27, k = sqrt(sum) / unit;
    if (k * k * unit * unit < sum)
        ++k;
    bool ok = 1000 * ((k << 27) + 140) < (Z(263) << 44);
    return {k, lg(den), ok, 0, false};
}
static Validation check(const Packet &m, const M &grid) {
    long first = m.p + 54;
#if defined(__SIZEOF_INT128__) && __SIZEOF_LONG__ == 8
    if (m.p <= 30)
        first = 61;
#endif
    auto r = verify_once(m, grid, first);
    if (r.boundary && first < m.p + 54)
        r = verify_once(m, grid, m.p + 54);
    if (r.boundary || getenv("PARITY_AUDIT")) {
        auto a = verify_once(m, grid, 0);
        if (!r.boundary && (a.steps != r.steps || a.accepted != r.accepted))
            throw runtime_error("dyadic and full integer checks disagree");
        r.bits = a.bits;
        r.steps = a.steps;
        r.accepted = a.accepted;
    }
    return r;
}
#undef SMALL_MATRIX
} // namespace wire
