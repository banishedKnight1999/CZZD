#pragma once
#include "short.hpp"
#include <memory>
#include <chrono>
#include <sstream>
static inline double now() {
    return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}
static inline long lg(const Z &z) {
    return (long)mpz_sizeinbase(z.get_mpz_t(), 2);
}
static inline long depth(const Rat &w) {
    return lg(w.get_den()) - lg(w.get_num());
} // k = ceil(-log2 w) for dyadic w
static inline Rat dyad(Z n, long k) {
    Rat x(n);
    x >>= k;
    return x;
}
static inline Rat approx(const R &a, long k) {
    return dyad(a.roundbits(k), k);
}
// Every probe apart from the reflected endpoint has the same image r=-1
// in the fixed residue field. Round to the nearest point on this dyadic grid.
static inline Rat cut(const Rat &x, long k) {
    k = max(0L, k);
    Rat t = x << k;
    Z i;
    mpz_fdiv_q(i.get_mpz_t(), t.get_num_mpz_t(), t.get_den_mpz_t());
    Z d = i + (Z(1) << k) + 504;
    return dyad(i + 504 - mpz_fdiv_ui(d.get_mpz_t(), 1009), k);
}
struct Tab {
    Rat x;
    int parity = 1;
    vector<R> c, val;
    vector<int> signs;
    long bits = 0;
};
static Tab signs_at(const FloatFrame &f, const Rat &x) {
    Tab t;
    t.x = x;
    t.bits = prec;
    auto s = f.eval(R::dyad(x));
    Cubic a(s.coeff());
    t.c = a.real;
    for (auto &c : a.real) {
        auto k = line(s.ke, s.kf, c);
        auto polar = Polar<R>(k, s.centered, s.component(c));
        R v = polar.value();
        require_precision(v.finite() && v.sgn(), "physical marker sign");
        t.signs.push_back(v.sgn());
        t.parity *= v.sgn();
        // The normalized marker varies smoothly even if the polar scale
        // changes rapidly. Only used to choose a center for the enclosure.
        R d = sq(polar.r) * (polar.s + polar.r * 2);
        t.val.push_back(v / sq(d * sq(d)));
    }
    return t;
}
static Tab signs_short(const low::Frame &f, const Rat &x) {
    Tab t;
    t.x = x;
    t.bits = 53;
    auto s = f.eval(R::dyad(x));
    auto g = s.coeff();
    Cubic a({g[0].ball(), g[1].ball(), g[2].ball(), g[3].ball()});
    t.c = a.real;
    for (auto &c : a.real) {
        auto k = line(s.ke, s.kf, low::D::read(c));
        auto polar = Polar<low::D>(k);
        R v = polar.value().ball();
        require_precision(v.sgn(), "short sign");
        t.signs.push_back(v.sgn());
        t.parity *= v.sgn();
        R h = polar.r.ball(), d = sq(h) * (polar.s.ball() + h * 2);
        t.val.push_back(v / sq(d * sq(d)));
    }
    return t;
}
// The cluster prediction uses *derivatives* of small matrix expressions.
// There is no multiplication across all roots, no polynomial interpolation,
// and no high-degree univariate coefficients.
template <class T> static inline T lift(const R &a) {
    return T(a);
}
template <class T> static inline Jet<T, 1> lift1(const D1 &x) {
    Jet<T, 1> r(lift<T>(x.a));
    r.d[0] = lift<T>(x.d[0]);
    return r;
}
template <class T> static T branch_log(const Slice<D1> &s, const array<D1, 4> &g, const T &z) {
    auto dg = lift<T>(g[3].d[0]);
    for (int i = 2; i >= 0; --i)
        dg = dg * z + lift<T>(g[i].d[0]);
    auto dc = (lift<T>(g[3].a * 3) * z + lift<T>(g[2].a * 2)) * z + lift<T>(g[1].a);
    Jet<T, 1> c(z);
    c.d[0] = -dg / dc;
    Mat<Jet<T, 1>> k;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            auto &a = s.ke[i][j];
            auto &b = s.kf[i][j];
            k[i][j] = {lift1<T>(a.a) + c * lift1<T>(b.a), lift1<T>(a.b) + c * lift1<T>(b.b)};
        }
    Zc<Jet<T, 1>> scalar;
    if (s.centered)
        scalar = {lift1<T>(s.base.a) + c * lift1<T>(s.delta.a),
                  lift1<T>(s.base.b) + c * lift1<T>(s.delta.b)};
    Polar<Jet<T, 1>> p(k, s.centered, scalar);
    auto g1 = p.value(), g2 = p.value(-1);
    return g1.d[0] / g1.a + g2.d[0] / g2.a;
}
static inline R log_slope(const FloatFrame &f, const Rat &x) {
    auto sr = f.eval(D1::variable(R::dyad(x), 0));
    auto g = sr.coeff();
    Cubic a({g[0].a, g[1].a, g[2].a, g[3].a});
    R z = (g[3].d[0] / g[3].a) * 72;
    for (auto &c : a.real)
        z = z + branch_log(sr, g, c);
    if (a.real.size() == 1)
        z = z + branch_log(sr, g, a.upper).a * 2;
    return z;
}
struct Record {
    long tables = 0, halves = 0, jumps = 0, probes = 0, slopes = 0, reprec = 0, checks = 0,
         contractions = 0;
    long short_ok = 0, short_try = 0, transverse = 0, corrections = 0, loss = 0, depth_at_lock = 0,
         largest_gain = 0, max_bits = 0;
    double parity_s = 0, jump_s = 0, enclose_s = 0;
    bool verbose = false, trace = false;
    vector<string> items;
    void push(const Tab &t) {
        if (!trace)
            return;
        ostringstream o;
        o << "[\"" << t.x.get_str(16) << "\"," << t.bits << ",[";
        int j = 0;
        for (int v : t.signs) {
            if (j++)
                o << ',';
            o << v;
        }
        o << "]]";
        items.push_back(o.str());
    }
};
// A Krawczyk image encloses all zeros in the input box. An interior
// inclusion and a scaled norm <1 prove existence and uniqueness.
struct Box {
    R r, c;
};
struct Certificate {
    Box trial;
    R i, j, k, l;
    long er = 0, ec = 0;
    Box bound(const FloatFrame &f, const R &r, const R &c) const {
        // A contraction of norm at most 1/2 gives an a posteriori
        // bound of twice the norm of the preconditioned residual.
        require_precision(arb_contains(trial.r.v, r.v) && arb_contains(trial.c.v, c.v),
                          "point outside certified box");
        auto s = f.eval(r);
        auto a = trace3(line(s.he, s.hf, c)), b = s.marker(c);
        auto u = i * a + j * b, v = k * a + l * b;
        long d = max(u.top() - er, v.top() - ec) + 1;
        return {r.with_error(d + er), c.with_error(d + ec)};
    }
};
struct Image {
    Box out;
    bool inside;
    Certificate cert;
};
// If center values and derivatives have already been computed, use
// those. Otherwise use the midpoint of the derivative over the box and
// evaluate only the two scalar equations at the center.
static Image image_bound(const FloatFrame &f, const Box &box, long er, long ec,
                         const J *ca = nullptr, const J *cb = nullptr) {
    auto [A, B] = equations(f, box.r, box.c);
    R rm = box.r.mid(), cm = box.c.mid(), a, b;
    auto u = ca ? ca->d[0] : A.d[0].mid(), v = ca ? ca->d[1] : A.d[1].mid();
    auto w = cb ? cb->d[0] : B.d[0].mid(), z = cb ? cb->d[1] : B.d[1].mid();
    R d = u * z - v * w;
    require_precision(d.sgn(), "Jacobian");
    R i = (z / d).mid(), j = (-v / d).mid(), k = (-w / d).mid(), l = (u / d).mid();
    if (ca && cb) {
        a = ca->a;
        b = cb->a;
    } else {
        auto center = f.eval(rm);
        a = trace3(line(center.he, center.hf, cm));
        b = center.marker(cm);
    }
    R r0 = rm - i * a - j * b, c0 = cm - k * a - l * b;
    R p = R(1) - i * A.d[0] - j * B.d[0], q = -i * A.d[1] - j * B.d[1];
    R s = -k * A.d[0] - l * B.d[0], t = R(1) - k * A.d[1] - l * B.d[1];
    R dr = box.r - rm, dc = box.c - cm;
    R rx = r0 + p * dr + q * dc, cx = c0 + s * dr + t * dc;
    bool inner = arb_contains_interior(box.r.v, rx.v) && arb_contains_interior(box.c.v, cx.v);
    bool tight = (p.absval() + q.absval() * R::pow2(ec - er)).abs_lt(-1) &&
                 (t.absval() + s.absval() * R::pow2(er - ec)).abs_lt(-1);
    return {{rx, cx}, inner && tight, {box, i, j, k, l, er, ec}};
}
struct Search {
    const Frame &frame;
    unique_ptr<FloatFrame> work;
    unique_ptr<low::Frame> small;
    bool short_on = low::available();
    Record rec;
    Tab lo, hi;
    bool locked = false;
    Box solution;
    Certificate certificate;
    Rat guard_lo = 0, guard_hi = 0;
    long bits = 0, lock_bits = 0, prepared = 0, initial_bits = 0;
    // Before this constant number of cuts the cost of two slopes
    // is usually higher than that of halving.
    long warm = 32;
    long next_test = 9;
    long next_zoom = 0;
    bool started = false;
    explicit Search(const Frame &f) : frame(f) {}
    void setup(long n) {
        if (work && n == bits) {
            prec = bits;
            return;
        }
        if (n <= 0 || n > numeric_limits<long>::max() / 32)
            throw overflow_error("precision out of machine range");
        bits = prec = n;
        rec.max_bits = max(rec.max_bits, bits);
        // Cache the coefficient balls. They remain valid at every lower
        // evaluation precision, including after a bracket is narrowed.
        if (!work || n > prepared) {
            long target = n <= 256 ? 256 : n;
            prec = target;
            work = make_unique<FloatFrame>(frame);
            prepared = target;
            prec = n;
        }
    }
    void increase(const char *why) {
        if (rec.verbose)
            cerr << "precision " << bits << " -> " << bits * 2 << " for " << why << '\n';
        rec.reprec++;
        setup(2 * bits);
    }
    Tab at(const Rat &x) {
        double start = now();
        if (short_on && bits <= 144 && !work->centered) {
            rec.short_try++;
            try {
                if (!small)
                    small = make_unique<low::Frame>(*work);
                Tab t = signs_short(*small, x);
                rec.short_ok++;
                rec.tables++;
                rec.push(t);
                rec.parity_s += now() - start;
                return t;
            } catch (Tighten) {
                short_on = false;
            }
        }
        for (;;) {
            try {
                Tab t = signs_at(*work, x);
                rec.tables++;
                rec.push(t);
                rec.parity_s += now() - start;
                return t;
            } catch (Tighten e) {
                increase(e.why);
            }
        }
    }
    void halve() {
        Rat w = hi.x - lo.x;
        long k = depth(w);
        Rat a = cut((lo.x + hi.x) / 2, k + 25);
        if (!(lo.x < a && a < hi.x))
            throw runtime_error("invalid interior cut");
        Tab t = at(a);
        if (t.parity == lo.parity)
            lo = std::move(t);
        else
            hi = std::move(t);
        rec.halves++;
    }
    R slope(const Rat &x, const Rat &w, long k) {
        for (;;) {
            try {
                R u = log_slope(*work, x) * R::dyad(w);
                require_precision(u.rad_lt(-k - 8), "scaled log derivative");
                rec.slopes++;
                return u;
            } catch (Tighten e) {
                increase(e.why);
            }
        }
    }
    bool zoom() {
        Rat w = hi.x - lo.x;
        long k = depth(w);
        if (k < 4)
            return false;
        double start = now();
        Rat x = cut(lo.x - w, 2 * k + 30), y = cut(lo.x - w * 2, 2 * k + 30);
        R a = slope(x, w, k), b = slope(y, w, k);
        rec.jump_s += now() - start;
        // Compute the proposal with a bounded dyadic grid. Scaling both
        // derivatives by the width removes the singular 1/w factor.
        R den = a - b;
        if (!den.sgn())
            return false;
        R mid = R::dyad(x) - R::dyad(y - x) * b / den;
        if (!mid.finite() || !mid.abs_lt(2))
            return false;
        Rat q = approx(mid, 2 * k + 16);
        // For a close group of m roots, m ~= (y-x)ab/(w(a-b)).
        // Its distance to an integer estimates the useful jump length.
        // It never decides a sign, and gates no acceptance test.
        long first = k;
        R mm = R::dyad(y - x) * a * b / (R::dyad(w) * den);
        if (mm.finite() && mm.abs_lt(12)) {
            R error = (mm - R::from(mm.roundbits(0))).absval();
            if (!error.abs_lt(-k))
                first = min(k, max(4L, 2 - error.top()));
        }
        for (long j = first; j >= 3; j = (j + 1) / 2) {
            const Rat rad = dyad(1, k + j);
            Rat u = cut(q - rad, k + j + 24), v = cut(q + rad, k + j + 24);
            if (u < lo.x)
                u = lo.x;
            if (v > hi.x)
                v = hi.x;
            if (!(u < v) || 2 * (v - u) > w)
                continue;
            ++rec.probes;
            Tab left = (u == lo.x ? lo : at(u)), right = (v == hi.x ? hi : at(v));
            if (left.parity != right.parity) {
                lo = std::move(left);
                hi = std::move(right);
                rec.jumps++;
                rec.largest_gain = max(rec.largest_gain, depth(hi.x - lo.x) - k);
                return true;
            }
        }
        return false;
    }
    bool enclose(long k, int m) {
        // Interpolate the crossing between certified endpoint markers.
        // For a small normalized marker refine the interpolation along the
        // ordered branch. In both coordinates the same rigorous rectangle
        // inclusion is required before the guard can be released.
        R a = R::dyad(lo.x), b = R::dyad(hi.x);
        R c = lo.c[m], d = hi.c[m];
        R t = (lo.val[m] / (lo.val[m] - hi.val[m])).mid();
        R rm = (a + (b - a) * t).mid(), cm = (c + (d - c) * t).mid();
        long er, ec;
        Image v{};
        const long scale = max({c.top(), d.top(), 0L});
        const long mark = max(lo.val[m].top(), hi.val[m].top());
        if (initial_bits > 256 || mark < -k - 48) {
            if (bits < initial_bits + 128)
                setup(initial_bits + 128);
            // Only point proposals use the midpoint derivative. The
            // Jacobian in image_bound encloses the full trial rectangle.
            long previous = bits, limit = 2;
            for (long t = 32; t < bits; t *= 2)
                ++limit;
            for (long j = 0;; j++) {
                auto sl = work->eval(D1::variable(rm, 0));
                auto g = sl.coeff();
                rec.transverse++;
                Cubic y({g[0].a, g[1].a, g[2].a, g[3].a});
                if (y.real.size() != lo.c.size())
                    return false;
                D1 h(y.real[m].mid());
                cm = h.a;
                R dg = g[3].d[0];
                for (int z = 2; z >= 0; z--)
                    dg = dg * h.a + g[z].d[0];
                R dh = (g[3].a * 3 * h.a + g[2].a * 2) * h.a + g[1].a;
                if (!dh.sgn())
                    return false;
                h.d[0] = (-dg / dh).mid();
                D1 w = sl.marker(h);
                if (!w.d[0].sgn())
                    return false;
                R dr = -w.a / w.d[0].mid(), dc = dr * h.d[0];
                long gap = max({dr.top(), dc.top() - scale, -bits});
                long lost = bits - min(accuracy(dr, bits), accuracy(dc, bits) + scale);
                if (rec.verbose)
                    cerr << "step " << j << " gap " << gap << " loss " << lost << " k " << k
                         << '\n';
                if (j && (gap <= -bits / 2 || j >= limit || gap >= previous - 1 ||
                          lost - bits >= gap - 4)) {
                    // The final two-dimensional residual also accounts for
                    // the displacement transverse to the cubic branch.
                    auto [A, B] = equations(*work, rm, cm);
                    R denom = A.d[0] * B.d[1] - A.d[1] * B.d[0];
                    if (!denom.sgn())
                        return false;
                    R u = (A.d[1] * B.a - A.a * B.d[1]) / denom;
                    R z = (B.d[0] * A.a - A.d[0] * B.a) / denom;
                    // Retain a radius of order w^3 once the bracket
                    // is deeper than the initial precision budget.
                    er = max({u.top() + 3, z.top() + 3 - scale, -bits + 16,
                              -max(3 * k - 2, initial_bits + 128)});
                    ec = er + scale;
                    if (er > -k)
                        return false;
                    Image box =
                        image_bound(*work, {rm.with_error(er), cm.with_error(ec)}, er, ec, &A, &B);
                    if (!box.inside)
                        return false;
                    rec.loss =
                        max(rec.loss, min(bits, max(0L, bits - min(accuracy(u, bits),
                                                                   accuracy(z, bits) + scale))));
                    v = std::move(box);
                    break;
                }
                previous = gap;
                rm = (rm + dr).mid();
                ++rec.corrections;
                if (!rm.finite() || !(rm - (a + b) / 2).abs_lt(1 - k))
                    return false;
            }
        } else {
            auto [A, B] = equations(*work, rm, cm);
            R denom = A.d[0] * B.d[1] - A.d[1] * B.d[0];
            if (!denom.sgn())
                return false;
            R dr = (A.d[1] * B.a - A.a * B.d[1]) / denom;
            R dc = (B.d[0] * A.a - A.d[0] * B.a) / denom;
            rm = (rm + dr).mid();
            cm = (cm + dc).mid();
            ++rec.corrections;
            if (!rm.finite() || !cm.finite())
                return false;
            if (!(rm - (a + b) / 2).abs_lt(1 - k))
                return false;
            er = max(-3 * k + 2, dr.top() - k + 1);
            ec = max(scale - 3 * k + 2, dc.top() - k + 1);
            if (er > -k)
                return false;
            Box trial{rm.with_error(er), cm.with_error(ec)};
            v = image_bound(*work, trial, er, ec);
        }
        if (!v.inside)
            return false;
        if (arb_lt(v.out.r.v, a.v) || arb_lt(b.v, v.out.r.v))
            return false;
        // A genuine crossing can be very close to a grid endpoint.
        // In this case check an expanded guard interval without changing
        // either endpoint used by the parity loop.
        if (!(arb_lt(a.v, v.out.r.v) && arb_lt(v.out.r.v, b.v))) {
            Rat w = hi.x - lo.x, u = cut(lo.x - w, k + 26), v0 = cut(hi.x + w, k + 26);
            if (u < -1)
                u = -1;
            if (v0 > 1)
                v0 = 1;
            if (!(arb_lt(R::dyad(u).v, v.out.r.v) && arb_lt(v.out.r.v, R::dyad(v0).v)))
                return false;
            if (at(u).parity != lo.parity || at(v0).parity != hi.parity)
                return false;
            guard_lo = u;
            guard_hi = v0;
        } else {
            guard_lo = lo.x;
            guard_hi = hi.x;
        }
        solution = v.out;
        certificate = v.cert;
        return true;
    }
    bool lock(long k) {
        short_on = false;
        if (lo.c.size() != hi.c.size())
            return false;
        double start = now();
        // The endpoint signs need only be computed once. For the box,
        // refresh narrow edge coordinates if they were recorded too early.
        auto narrow = [&](Tab &t) {
            for (auto &c : t.c)
                if (!c.rad_lt(-2 * k + max(0L, c.top()) - 6))
                    return false;
            for (auto &v : t.val)
                if (!v.rad_lt(-2 * k - 6))
                    return false;
            return true;
        };
        for (auto t : {&lo, &hi})
            if (!narrow(*t)) {
                while (!narrow(*t)) {
                    if (t->bits >= bits)
                        increase("cut coordinates");
                    *t = at(t->x);
                }
            }
        for (int i = 0; i < int(lo.c.size()); i++)
            if (lo.signs[i] != hi.signs[i]) {
                rec.checks++;
                try {
                    if (enclose(k, i)) {
                        rec.depth_at_lock = k;
                        lock_bits = bits;
                        rec.enclose_s += now() - start;
                        return locked = true;
                    }
                } catch (Tighten) {
                }
            }
        rec.enclose_s += now() - start;
        return false;
    }
    void isolate() {
        if (locked)
            return;
        if (!started) {
            setup(144);
            lo = at(-1);
            // The other endpoint is known exactly by the involution.
            hi.x = 1;
            hi.parity = -lo.parity;
            hi.bits = lo.bits;
            for (int j = int(lo.c.size()) - 1; j >= 0; j--) {
                hi.c.push_back(-lo.c[j]);
                hi.val.push_back(-lo.val[j]);
                hi.signs.push_back(-lo.signs[j]);
            }
            rec.push(hi);
            if (lo.parity == hi.parity)
                throw runtime_error("incorrect antipodal parity");
            next_zoom = warm;
            initial_bits = bits;
            started = true;
        }
        for (;;) {
            long k = depth(hi.x - lo.x);
            if (rec.verbose)
                cerr << k << " bits " << bits << " roots " << lo.c.size() << " " << hi.c.size()
                     << " steps " << rec.halves << " " << rec.jumps << '\n';
            if (lo.parity == hi.parity)
                throw runtime_error("lost crossing");
            if (bits < 5 * k + 48)
                setup(max(bits * 2, 5 * k + 48));
            if (k >= next_test) {
                if (lock(k))
                    return;
                next_test = k + (k < 18 ? 4 : 8);
            }
            if (k >= next_zoom) {
                bool did = zoom();
                if (did) {
                    next_test = next_zoom = k + 1;
                    continue;
                }
                next_zoom = k + 6;
            }
            halve();
        }
    }
    static long accuracy(const R &v, long cap) {
        if (v.rad_lt(-cap))
            return cap;
        return -fmpz_get_si(MAG_EXPREF(arb_radref(v.v)));
    }
    // Count a contraction only when the next precision target is proved
    // (or the request is met). Otherwise continue narrowing the same
    // sign-certified interval. The target is a precision, not an iteration cap.
    Box refine(long goal) {
        for (;;) {
            isolate();
            bool advance = false;
            double start = now();
            for (;;) {
                auto &r = solution.r, &c = solution.c;
                long have = min(accuracy(r, goal), accuracy(c, goal));
                if (have >= goal) {
                    rec.enclose_s += now() - start;
                    return solution;
                }
                long need = min(goal, max(8L, have + max(1L, have / 4)));
                long budget = need + max({64L, rec.depth_at_lock, rec.loss + 48});
                // A well-conditioned root gains almost twice the known
                // bits in one correction. Preserve that gain on the first try.
                long likely = min(goal, have + max(1L, have - 16));
                budget = max(budget, min(need + max(2 * lock_bits, need / 2), likely + 64));
                if (bits < budget)
                    setup(budget);
                // Estimate rounding loss from the preconditioned residual.
                // Charge one extra evaluation to each successful contraction.
                long ceiling = need + max({2 * lock_bits, need / 2, rec.loss + 96});
                for (int attempt = 0;; ++attempt)
                    try {
                        R rm = r.mid(), cm = c.mid();
                        auto [a, b] = equations(*work, rm, cm);
                        R den = a.d[0] * b.d[1] - a.d[1] * b.d[0];
                        require_precision(den.sgn(), "singular center");
                        R r1 = (rm + (a.d[1] * b.a - a.a * b.d[1]) / den).mid();
                        R c1 = (cm + (b.d[0] * a.a - a.d[0] * b.a) / den).mid();
                        Box w = certificate.bound(*work, r1, c1);
                        if (!w.r.rad_lt(-need) || !w.c.rad_lt(-need)) {
                            if (!attempt && bits < ceiling) {
                                auto good = min(accuracy(w.r, need), accuracy(w.c, need));
                                setup(min(ceiling, bits + max(32L, need - good + 16)));
                                continue;
                            }
                            advance = true;
                            break;
                        }
                        Box tighter{intersect(r, w.r), intersect(c, w.c)};
                        if (!tighter.r.rad_lt(-need) || !tighter.c.rad_lt(-need)) {
                            advance = true;
                            break;
                        }
                        solution = std::move(tighter);
                        rec.contractions++;
                        break;
                    } catch (Tighten) {
                        advance = true;
                        break;
                    }
                if (advance)
                    break;
            }
            rec.enclose_s += now() - start;
            if (advance) {
                setup(lock_bits);
                locked = false;
                next_test = depth(hi.x - lo.x) + 3;
            }
        }
    }
};
