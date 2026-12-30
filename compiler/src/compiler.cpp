#include "proxy.hpp"
#include "diagonal.hpp"
#include <iomanip>
// Streaming format: p, optional initial recovery precision (0 = automatic),
// warmup depth, denominator and 128 row-major signed hexadecimal numerators.
// Keep rounding in GMP even for long, unbalanced input fractions.
static void to_grid(Z &x, const Z &den, long shift) {
    Z rem;
    x <<= shift;
    mpz_fdiv_qr(x.get_mpz_t(), rem.get_mpz_t(), x.get_mpz_t(), den.get_mpz_t());
    rem <<= 1;
    if (rem > den || (rem == den && mpz_odd_p(x.get_mpz_t())))
        ++x;
    if (abs(x) > (Z(1) << shift) + 140)
        throw runtime_error("target coordinate exceeds input promise");
}
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try {
        long p, work, warm;
        while (cin >> dec >> p >> work >> warm >> hex) {
            if (p < 1 || work < 0 || p > numeric_limits<long>::max() / 128 || warm < 0)
                throw runtime_error("invalid precision");

            double start = now();
            Z den;
            if (!(cin >> den) || den <= 0)
                throw runtime_error("invalid denominator");
            M grid;
            for (auto &row : grid)
                for (auto &z : row) {
                    if (!(cin >> z.a >> z.b))
                        throw runtime_error("truncated input");
                    to_grid(z.a, den, p + 44);
                    to_grid(z.b, den, p + 44);
                }
            diagonal::Axes axes;
            const bool direct = diagonal::recognize(grid, p, axes);
            auto proxy = direct ? Proxy{} : compact_proxy(grid, p);
            double base = now();
            Search search(proxy.f);
            auto &s = search.rec;
            search.warm = warm;
            bool debug = getenv("PARITY_DEBUG");
            s.verbose = debug;
            s.trace = getenv("PARITY_TRACE");
            double sel = 0, rec = 0, ver = 0;
            bool automatic = work == 0;
            if (direct)
                work = p + 104;
            else if (!work)
                work = p + 133;
            long first_work = work;
            vector<string> fails;
            for (;;) {
                if (work < 1 || work > numeric_limits<long>::max() / 64)
                    throw overflow_error("precision out of range");

                auto ts = now();
                prec = search.bits;
                if (automatic && !direct) {
                    search.isolate();
                    // Use the measured loss in the two-dimensional
                    // correction to set the first precision for recovery.
                    // It is a scheduling choice, not an acceptance bound.
                    if (s.loss > 0)
                        work = min(9 * (p + 64), work + 4 * (s.loss + 64));
                    first_work = work;
                    automatic = false;
                }
                auto box = direct ? Box{} : search.refine(work + 8);
                auto tr = now();
                sel += tr - ts;

                prec = work;
                gate::ambiguous = 0;
                gate::decision_bits = 2 * p + 44;
                if (debug)
                    cerr << "recover " << work << '\n';
                try {
                    auto g = direct ? gate::Gates{diagonal::synthesize(grid, p, axes), -1, 0}
                                    : gate::recover(proxy, box);
                    auto msg = wire::encode(g.word, p);
                    string packet = wire::stream(msg);
                    auto tv = now();
                    rec += tv - tr;
                    auto decoded = wire::decode(packet);
                    if (decoded.p != p)
                        throw runtime_error("precision mismatch");
                    auto v = wire::check(decoded, grid);
                    ver += now() - tv;
                    if (v.accepted) {
                        auto finish = now();
                        auto cache = proxy.f.cache.get();
                        if (cache && getenv("PARITY_AUDIT")) {

                            confirm_cache(grid, p, *cache);
                        }
                        cout << dec << setprecision(10) << "{\"p\":" << p
                             << ",\"sec\":" << finish - start << ",\"proxy_s\":" << base - start
                             << ",\"basis_s\":" << sel << ",\"recover_s\":" << rec
                             << ",\"verify_s\":" << ver
                             << ",\"axis\":" << (cache ? cache->axis : -1)
                             << ",\"scale_e\":" << (cache ? cache->expE : 0)
                             << ",\"scale_h\":" << (cache ? cache->expH : 0)
                             << ",\"direct\":" << (direct ? "true" : "false")
                             << ",\"proxy_bits\":" << (cache ? cache->expD : 0)
                             << ",\"frame_bits\":" << (cache ? max(cache->expE, cache->expH) : 0)
                             << ",\"projection_bits\":" << (cache ? cache->peak : 0)
                             << ",\"projection_passes\":" << (cache ? cache->builds : 0)
                             << ",\"first_work\":" << first_work << ",\"peak_bits\":"
                             << max({work, search.prepared, cache ? cache->peak : 0L})
                             << ",\"check_precision\":" << v.precision
                             << ",\"check_boundary\":" << v.boundary
                             << ",\"matrix_bits\":" << (v.bits ? to_string(v.bits) : "null")
                             << ",\"tables\":" << s.tables << ",\"halves\":" << s.halves
                             << ",\"jumps\":" << s.jumps << ",\"probes\":" << s.probes
                             << ",\"slopes\":" << s.slopes << ",\"max_bits\":" << s.max_bits
                             << ",\"work\":" << work << ",\"checks\":" << s.checks
                             << ",\"short_try\":" << s.short_try << ",\"short_ok\":" << s.short_ok
                             << ",\"loss\":" << s.loss << ",\"transverse\":" << s.transverse
                             << ",\"corrections\":" << s.corrections << ",\"reprec\":" << s.reprec
                             << ",\"contractions\":" << s.contractions
                             << ",\"depth\":" << s.depth_at_lock
                             << ",\"max_gain\":" << s.largest_gain << ",\"parity_s\":" << s.parity_s
                             << ",\"jump_s\":" << s.jump_s << ",\"enclose_s\":" << s.enclose_s
                             << ",\"right_chart\":" << g.chart
                             << ",\"right_real_roots\":" << g.root_count
                             << ",\"zero_cases\":" << gate::ambiguous << ",\"interval\":[\""
                             << search.guard_lo.get_str(16) << "\",\""
                             << search.guard_hi.get_str(16) << "\"]"

                             << ",\"r\":\"" << box.r.roundbits(work).get_str(16) << "\""
                             << ",\"steps\":" << v.steps << ",\"packet\":\"" << packet
                             << "\",\"adjustments\":[";
                        int j = 0;
                        for (auto &t : fails) {
                            if (j++)
                                cout << ',';
                            cout << '"' << t << '"';
                        }
                        cout << "],\"trace\":[";
                        j = 0;
                        for (auto &o : s.items) {
                            if (j++)
                                cout << ',';
                            cout << o;
                        }
                        cout << "]}\n" << flush;
                        break;
                    }
                    fails.push_back("final distance");
                } catch (Tighten e) {
                    rec += now() - tr;
                    fails.push_back(string(gate::stage) + ": " + e.why);
                }
                if (debug)
                    cerr << "more precision needed for " << fails.back() << '\n';
                // More digits for the same formula. Never change the selected family.
                work *= 2;
            }
        }
    } catch (Tighten e) {
        cerr << e.why << '\n';
        return 2;
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 3;
    }
}
