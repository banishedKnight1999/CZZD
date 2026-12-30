// Multiply the emitted physical words, multiplexed phases and child
// circuits in matrix order. All arithmetic uses enclosing real balls.
// No phase maximization and no reuse of the matrix decomposition.
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/acb_mat.h>
#include <flint/fmpq.h>
#include <flint/fmpz.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <memory>
using namespace std;
constexpr long prec = 192;
int phase_bits, leaf_bits, leaves = 0;
struct M {
    acb_mat_t v;
    explicit M(int d) { acb_mat_init(v, d, d); }
    M(const M &) = delete;
    ~M() { acb_mat_clear(v); }
    acb_ptr at(int i, int j) { return acb_mat_entry(v, i, j); }
    void read(int d, int k, bool radius) {
        for (int i = 0; i < d; i++)
            for (int j = 0; j < d; j++) {
                for (arb_ptr r : {acb_realref(at(i, j)), acb_imagref(at(i, j))}) {
                    string text;
                    if (!(cin >> text))
                        throw runtime_error("incomplete matrix");
                    fmpz_t a;
                    fmpz_init(a);
                    if (fmpz_set_str(a, text.c_str(), 16) != 0)
                        throw runtime_error("integer");
                    arb_set_fmpz(r, a);
                    fmpz_clear(a);
                    arb_mul_2exp_si(r, r, -k);
                    if (radius)
                        arb_add_error_2exp_si(r, -k);
                }
            }
    }
};
void mult(M &v, M &tmp, M &u, int d) {
    for (int row : {0, d})
        for (int col : {0, d}) {
            acb_mat_t a, b;
            acb_mat_window_init(a, v.v, row, col, row + d, col + d);
            acb_mat_window_init(b, tmp.v, row, col, row + d, col + d);
            acb_mat_mul(b, u.v, a, prec);
            acb_mat_window_clear(a);
            acb_mat_window_clear(b);
        }
    acb_mat_swap(v.v, tmp.v);
}
void flip(M &v, int mask, int d) {
    for (int k = 0; k < d; k++)
        if (__builtin_parity(k & mask))
            for (int j = 0; j < 2 * d; j++)
                acb_swap(v.at(k, j), v.at(k + d, j));
}
void had(M &v, int d, int sign) {
    arb_t s;
    arb_init(s);
    arb_rsqrt_ui(s, 2, prec);
    if (sign < 0)
        arb_neg(s, s);
    acb_t a, b;
    acb_init(a);
    acb_init(b);
    for (int i = 0; i < d; i++)
        for (int j = 0; j < 2 * d; j++) {
            auto x = v.at(i, j), y = v.at(i + d, j);
            acb_add(a, x, y, prec);
            acb_sub(b, x, y, prec);
            acb_mul_onei(x, a);
            acb_mul_onei(y, b);
            acb_mul_arb(x, x, s, prec);
            acb_mul_arb(y, y, s, prec);
        }
    acb_clear(a);
    acb_clear(b);
    arb_clear(s);
}
void rotate(M &v, const vector<long> &m, int d) {
    fmpq_t f;
    fmpq_init(f);
    acb_t z;
    acb_init(z);
    for (int i = 0; i < d; i++) {
        fmpq_set_si(f, m[i], 1UL << phase_bits);
        arb_sin_cos_pi_fmpq(acb_imagref(z), acb_realref(z), f, prec);
        for (int j = 0; j < 2 * d; j++)
            acb_mul(v.at(i, j), v.at(i, j), z, prec);
        acb_conj(z, z);
        for (int j = 0; j < 2 * d; j++)
            acb_mul(v.at(i + d, j), v.at(i + d, j), z, prec);
    }
    acb_clear(z);
    fmpq_clear(f);
}
void circuit(M &u, int n) {
    if (n == 3) {
        ++leaves;
        u.read(8, leaf_bits, true);
        return;
    }
    int d = 1 << (n - 1);
    int mask;
    if (!(cin >> mask) || mask < 0 || mask >= d || bool(mask) != (n <= 6))
        throw runtime_error("mask");
    vector<long> m[3];
    for (auto &v : m) {
        v.resize(d);
        for (auto &x : v)
            if (!(cin >> x))
                throw runtime_error("phase data");
    }
    M child(d), tmp(2 * d);
    circuit(child, n - 1);
    for (int i = 0; i < d; i++)
        for (int j = 0; j < d; j++)
            for (int k : {0, d})
                acb_set(u.at(i + k, j + k), child.at(i, j));
    rotate(u, m[2], d);
    flip(u, mask, d);
    had(u, d, -1);
    for (int it = 0; it < 2; it++) {
        // A fresh matrix has zero off-diagonal blocks at every level.
        acb_mat_zero(child.v);
        circuit(child, n - 1);
        mult(u, tmp, child, d);
        if (it == 0)
            rotate(u, m[1], d);
    }
    had(u, d, 1);
    flip(u, mask, d);
    rotate(u, m[0], d);
    acb_mat_zero(child.v);
    circuit(child, n - 1);
    mult(u, tmp, child, d);
}
// Read the actual single-qubit and parallel ZZ gates. A consecutive
// diagonal segment is combined using integer exponents before evaluating
// the phase for each row. No target-dependent phase fit is used.
static void local_h(M &v, int N, int q, int sign) {
    const int d = N >> (q + 1);
    arb_t s;
    arb_init(s);
    arb_rsqrt_ui(s, 2, prec);
    if (sign < 0)
        arb_neg(s, s);
    acb_t a, b;
    acb_init(a);
    acb_init(b);
    for (int i = 0; i < N; i++)
        if (!(i & d))
            for (int j = 0; j < N; j++) {
                auto x = v.at(i, j), y = v.at(i + d, j);
                acb_add(a, x, y, prec);
                acb_sub(b, x, y, prec);
                acb_mul_onei(x, a);
                acb_mul_onei(y, b);
                acb_mul_arb(x, x, s, prec);
                acb_mul_arb(y, y, s, prec);
            }
    acb_clear(a);
    acb_clear(b);
    arb_clear(s);
}
static void shift(M &u, int n) {
    int N = 1 << n;
    vector<int> e(N, 0);
    auto apply = [&]() {
        fmpq_t angle;
        fmpq_init(angle);
        acb_t factor;
        acb_init(factor);
        for (int k = 0; k < N; k++)
            if (e[k]) {
                fmpq_set_si(angle, e[k], 2 * N);
                arb_sin_cos_pi_fmpq(acb_imagref(factor), acb_realref(factor), angle, prec);
                for (int j = 0; j < N; j++)
                    acb_mul(u.at(k, j), u.at(k, j), factor, prec);
                e[k] = 0;
            }
        acb_clear(factor);
        fmpq_clear(angle);
    };
    int count;
    if (!(cin >> count) || count < 0 || count > 40 * n * n)
        throw runtime_error("phase gate count");
    int layers = 0;
    for (int it = 0; it < count; it++) {
        string op;
        int q, r, m;
        if (!(cin >> op))
            throw runtime_error("phase opcode");
        if (op == "h") {
            if (!(cin >> q >> m) || q < 0 || q >= n || (m != 1 && m != -1))
                throw runtime_error("phase H");
            apply();
            local_h(u, N, q, m);
        } else if (op == "z" || op == "zz" || op == "pair") {
            int occupied = 0, last = -1;
            for (int h = 0; h < (op == "pair" ? 2 : 1); h++) {
                if (!(cin >> q) || q < 0 || q >= n)
                    throw runtime_error("phase qubit");
                int mask = N >> (q + 1);
                if (op != "z") {
                    if (!(cin >> r) || r <= q || r >= n)
                        throw runtime_error("phase link");
                    mask |= N >> (r + 1);
                    if (mask == last)
                        throw runtime_error("repeated phase link");
                    occupied |= mask;
                    last = mask;
                }
                if (!(cin >> m) || m <= -4 * N || m >= 4 * N)
                    throw runtime_error("phase angle");
                for (int k = 0; k < N; k++)
                    e[k] = (e[k] + (__builtin_parity(k & mask) ? -m : m)) % (4 * N);
            }
            if (__builtin_popcount(occupied) > 3)
                throw runtime_error("many phase wires");
            if (occupied)
                layers++;
        } else
            throw runtime_error("unknown phase instruction");
    }
    apply();
    if (layers != 4 * ((n * (n - 1) + 3) / 4))
        throw runtime_error("phase layer count");
}
int main() {
    ios::sync_with_stdio(false);
    int n, r;
    if (!(cin >> n >> r >> phase_bits >> leaf_bits) || n < 4 || n > 10 || phase_bits != 48 ||
        leaf_bits != 160 || r < 0 || r > 1074)
        return 2;
    M u(1 << n), target(1 << n);
    target.read(1 << n, r, false);
    circuit(u, n);
    if (n >= 9)
        shift(u, n);
    string junk;
    if (cin >> junk)
        throw runtime_error("extra records");
    acb_mat_sub(u.v, u.v, target.v, prec);
    arb_t e;
    arb_init(e);
    acb_mat_frobenius_norm(e, u.v, prec);
    if (!arb_is_finite(e))
        throw runtime_error("norm");
    mag_t top;
    mag_init(top);
    arb_get_mag(top, e);
    int exponent = -1;
    while (exponent > -150 && mag_cmp_2exp_si(top, exponent - 1) < 0)
        --exponent;
    if (mag_cmp_2exp_si(top, exponent) >= 0)
        return 3;
    cout << leaves << " " << exponent << " " << flush;
    arb_printn(e, 22, 0);
    printf("\n");
    fflush(stdout);
    mag_clear(top);
    arb_clear(e);
}
