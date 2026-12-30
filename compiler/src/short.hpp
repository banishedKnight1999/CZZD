#pragma once
#include "matrix.hpp"
#include <cfenv>
// A single 53-bit pass on the polynomial part of a sign probe. The cubic
// solver is shared with the high precision pass. A sign is recorded only
// if the entire interval is positive or the entire interval is negative.
namespace low {

inline bool available() {
#if defined(__FAST_MATH__) || defined(PARITY_NO_SHORT)
    return false;
#else
    return numeric_limits<double>::is_iec559 && numeric_limits<double>::digits == 53 &&
           fegetround() == FE_TONEAREST;
#endif
}
struct D {
    double mid = 0, rad = 0;
    D() = default;
    D(long v) : mid(double(v)) {} // small integer constants
    D(double m, double r) : mid(m), rad(r) {}
    // All radii are sums of nonnegative terms, at most 12 rounded
    // operations on any one path. The floor covers tiny absolute errors.
    static constexpr double unit = 0x1p-52, pad = 0x1.000000000004p+0, floor = 0x1p-400;
    static D enclosure(double m, double r) { return D(m, (r + unit * abs(m) + floor) * pad); }
    static D read(const R &r) {
        if (arb_is_zero(r.v))
            return D();
        require_precision(r.finite(), "small interval");
        auto d = enclosure(arf_get_d(arb_midref(r.v), ARF_RND_NEAR), mag_get_d(arb_radref(r.v)));
        require_precision(isfinite(d.rad), "small exponent range");
        return d;
    }
    R ball() const {
        require_precision(isfinite(mid) && isfinite(rad) && rad >= 0, "finite 53-bit ball");
        R a;
        arb_set_d(a.v, mid);
        if (rad) {
            R t;
            arb_set_d(t.v, rad);
            arb_add_error(a.v, t.v);
        }
        return a;
    }
    D operator-() const { return {-mid, rad}; }
    friend D operator+(D a, D b) { return enclosure(a.mid + b.mid, a.rad + b.rad); }
    friend D operator-(D a, D b) { return enclosure(a.mid - b.mid, a.rad + b.rad); }
    friend D operator*(D a, D b) {
        return enclosure(a.mid * b.mid, abs(a.mid) * b.rad + (abs(b.mid) + b.rad) * a.rad);
    }
    friend D operator/(D a, long n) {
        return enclosure(a.mid / n, a.rad / n); // n=2,3 or 4
    }
    friend D root(D x) {
        require_precision(x.mid > x.rad && x.mid > 0x1p-400 && isfinite(x.mid),
                          "53-bit square root");
        double t = std::sqrt(x.mid);
        return enclosure(t, x.rad / t);
    }
};
inline void accum(D &z, const D &x, const D &y) {
    double t = x.mid * y.mid;
    z = D::enclosure(z.mid + t, z.rad + (abs(x.mid) * y.rad + (abs(y.mid) + y.rad) * x.rad) +
                                    D::unit * abs(t));
}
inline void subtract(D &z, const D &x, const D &y) {
    accum(z, -x, y);
}
inline void accumulate_scaled(D &z, const D &x, const D &y) {
    accum(z, x, y);
}
struct Frame {
    array<D, 640> b;
    array<D, 20> scalar;
    explicit Frame(const FloatFrame &f) {
        for (int j = 0; j < 640; j++)
            b[j] = D::read(f.b[j]);
    }
    Slice<D> eval(const R &r) const { return evaluate_at(D::read(r), b, scalar, false); }
};

} // namespace low
