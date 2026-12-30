// Enclose the optimizer circuit at the returned binary64 angles.
#include <gmpxx.h>
#include <iostream>
#include <array>
#include <stdexcept>
using namespace std;
using Z = mpz_class;
#include <flint/arb.h>
#include <flint/acb.h>
#include <flint/arb_mat.h>
#include <flint/acb_mat.h>
#include <flint/fmpz.h>
namespace replay {
static long nbits;
struct Real {
    arb_t v;
    Real() { arb_init(v); }
    Real(const Real &x) : Real() { arb_set(v, x.v); }
    Real &operator=(const Real &x) {
        arb_set(v, x.v);
        return *this;
    }
    explicit Real(const Z &z) : Real() {
        fmpz_t a;
        fmpz_init(a);
        fmpz_set_mpz(a, z.get_mpz_t());
        arb_set_round_fmpz(v, a, nbits);
        fmpz_clear(a);
    }
    ~Real() { arb_clear(v); }
    int sign() const { return arb_is_positive(v) ? 1 : arb_is_negative(v) ? -1 : 0; }
    Real operator-() const {
        Real r;
        arb_neg(r.v, v);
        return r;
    }
    friend Real operator+(const Real &x, const Real &y) {
        Real z;
        arb_add(z.v, x.v, y.v, nbits);
        return z;
    }
    friend Real operator-(const Real &x, const Real &y) {
        Real z;
        arb_sub(z.v, x.v, y.v, nbits);
        return z;
    }
    friend Real operator*(const Real &x, const Real &y) {
        Real z;
        arb_mul(z.v, x.v, y.v, nbits);
        return z;
    }
    friend Real operator/(const Real &x, const Real &y) {
        Real z;
        arb_div(z.v, x.v, y.v, nbits);
        return z;
    }
    friend Real operator/(const Real &x, long j) {
        Real z;
        arb_div_si(z.v, x.v, j, nbits);
        return z;
    }
};
struct Block {
    acb_mat_t m;
    explicit Block(int h = 4, int w = 4) { acb_mat_init(m, h, w); }
    Block(const Block &) = delete;
    Block &operator=(const Block &) = delete;
    ~Block() { acb_mat_clear(m); }
    acb_ptr at(int i, int j) { return acb_mat_entry(m, i, j); }
    void put(int i, int j, const Real &x, const Real &y) { acb_set_arb_arb(at(i, j), x.v, y.v); }
    void times(const Block &a, const Block &b) { acb_mat_mul(m, a.m, b.m, nbits); }
    void adjoint(const Block &a) { acb_mat_conjugate_transpose(m, a.m); }
    Real trace() {
        Real z;
        for (long i = 0; i < acb_mat_nrows(m); i++)
            arb_add(z.v, z.v, acb_realref(at(i, i)), nbits);
        return z;
    }
};
static Real sine(const Real &a) {
    Real x;
    arb_sin(x.v, a.v, nbits);
    return x;
}
static Real cosine(const Real &a) {
    Real x;
    arb_cos(x.v, a.v, nbits);
    return x;
}
static void read_bin(Real &x) {
    Z a;
    int b;
    if (!(cin >> a >> b) || b < 0)
        throw runtime_error("coordinate");
    x = Real(a);
    arb_mul_2exp_si(x.v, x.v, -b);
}
static void apply(Block &w, Block &v, Block &temp) {
    temp.times(v, w);
    acb_mat_swap(w.m, temp.m);
}
static void qubit(Block &w, int bit, const Real &a, const Real &x, const Real &y, const Real &z) {
    Block v(8, 8), temp(8, 8);
    for (int i = 0; i < 8; i++)
        if (!(i & bit)) {
            v.put(i, i, a, z);
            v.put(i | bit, i | bit, a, -z);
            v.put(i, i | bit, y, x);
            v.put(i | bit, i, -y, x);
        }
    apply(w, v, temp);
}
static void unit(Block &w, int bit, const Real *t, int pos, int dim) {
    auto a = cosine(t[pos]), b = sine(t[pos]);
    if (dim == 3)
        qubit(w, bit, a * cosine(t[pos + 1]), b * cosine(t[pos + 2]), b * sine(t[pos + 2]),
              a * sine(t[pos + 1]));
    else if (dim == 2)
        qubit(w, bit, a, b * cosine(t[pos + 1]), b * sine(t[pos + 1]), Real());
    else
        qubit(w, bit, a, Real(), b, Real());
}
static void construct(Block &w, const Real *t) {
    acb_mat_one(w.m);
    Real pi;
    arb_const_pi(pi.v, nbits);
    Real quarter = pi / 4, h = Real(1) / 2;
    int cur = 42;
    int q3[] = {24, 26, 28, 30, 32, 34, 37, 38, 39};
    for (int j = 0; j <= 8; j++) {
        if (j > 0) {
            Real a = j == 7 ? Real() : j == 6 ? quarter : t[cur++];
            Real b = j == 3 ? Real() : t[cur++], c = t[cur++];
            Block v(8, 8), temp(8, 8);
            for (int z = 0; z < 8; z++) {
                int s1 = 1 - 2 * ((z >> 2) & 1), s2 = 1 - 2 * ((z >> 1) & 1), s3 = 1 - 2 * (z & 1);
                Real s = Real(s1 * s2) * a + Real(s1 * s3) * b + Real(s2 * s3) * c;
                v.put(z, z, cosine(s), sine(s));
            }
            apply(w, v, temp);
        }
        if (!j)
            unit(w, 4, t, 0, 3);
        if (j == 3 || j == 5)
            qubit(w, 4, h, -h, -h, h);
        if (j == 8) {
            auto ang = t[3] - quarter;
            qubit(w, 4, cosine(ang), Real(), Real(), sine(ang));
            unit(w, 4, t, 4, 1);
        }
        unit(w, 2, t, 5 + 2 * j, j == 8 ? 3 : 2);
        unit(w, 1, t, q3[j], j < 5 ? 2 : (j == 5 || j == 8) ? 3 : 1);
    }
    if (cur != 63)
        throw runtime_error("gate count");
}
static bool certify(const Block &w, const Block &R0, int pass) {
    // The independent input proof certifies ||U-R0|| <= 2^-64.
    // Prove PD at 1-2^-37 for hits, disprove PSD at 1+2^-37 for misses.
    Block D(8, 8), Dh(8, 8), mat(8, 8);
    acb_mat_sub(D.m, w.m, R0.m, nbits);
    acb_mat_scalar_mul_2exp_si(D.m, D.m, 27);
    Dh.adjoint(D);
    mat.times(Dh, D);
    acb_mat_neg(mat.m, mat.m);
    Real rho(1);
    arb_mul_2exp_si(rho.v, rho.v, -37);
    Real limit = pass ? Real(1) - rho : Real(1) + rho;
    for (int i = 0; i < 8; i++)
        arb_add(acb_realref(mat.at(i, i)), acb_realref(mat.at(i, i)), (limit * limit).v, nbits);
    for (int i = 1; i <= 8; i++) {
        acb_mat_t minor;
        acb_mat_window_init(minor, mat.m, 0, 0, i, i);
        acb_t det;
        acb_init(det);
        acb_mat_det(det, minor, nbits);
        bool positive = arb_is_positive(acb_realref(det)),
             negative = arb_is_negative(acb_realref(det));
        acb_clear(det);
        acb_mat_window_clear(minor);
        if (pass && !positive)
            return false;
        if (!pass && negative)
            return true;
    }
    return pass;
}
static int check() {
    nbits = 192;
    int id;
    while (cin >> id) {
        Block R0(8, 8);
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++) {
                Real x, y;
                read_bin(x);
                read_bin(y);
                R0.put(i, j, x, y);
            }
        for (int idx = 0; idx < 16; idx++) {
            int pass;
            if (!(cin >> pass) || (pass != 0 && pass != 1))
                throw runtime_error("hit");
            Real t[63];
            for (auto &a : t)
                read_bin(a);
            Block w(8, 8);
            bool ok = false;
            for (nbits = 192; nbits <= 1536; nbits *= 2) {
                construct(w, t);
                if (certify(w, R0, pass)) {
                    ok = true;
                    break;
                }
            }
            if (!ok)
                throw runtime_error("uncertified target " + to_string(id) + " start " +
                                    to_string(idx + 1));
            cout << id << ' ' << (idx + 1) << ' ' << pass << ' ' << nbits << '\n';
        }
        cout << flush;
    }
    return 0;
}
} // namespace replay
int main() {
    try {
        return replay::check();
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
