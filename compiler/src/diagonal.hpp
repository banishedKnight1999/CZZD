#pragma once
#include "codec.hpp"
// Local changes of basis can turn a diagonal unitary into a dense matrix.
// Detect that property using only exact inner products with the input grid.
// q=0,1,2 refers to physical qubits in most-significant-first order.
namespace diagonal {
using Dir = array<Z, 3>;
struct Axes {
    array<Dir, 3> in{}, out{};
};
static Z norm(const Dir &v) {
    return v[0] * v[0] + v[1] * v[1] + v[2] * v[2];
}
static bool possible(const M &a, long p) {
    // A local diagonal unitary has Schmidt rank <=2 across each single
    // qubit cut. One 3x3 minor is a cheap necessary test for this family.
    const G &x = a[0][0], &y = a[0][1], &z = a[0][2];
    const G &u = a[0][4], &v = a[0][5], &w = a[0][6];
    const G &l = a[4][0], &m = a[4][1], &n = a[4][2];
    G d = x * (v * n - w * m) - y * (u * n - w * l) + z * (u * m - v * l);
    long e = 2 * p + 133; // 3(p+44)-(p-1), a cheap prefilter only
    return abs(d.a) <= (Z(1) << e) && abs(d.b) <= (Z(1) << e);
}
static bool axes(const M &a, int bit, const Z &normgrid, Dir &in, Dir &out) {
    M t[3];
    Dir vectors[3];
    for (int j = 0; j < 3; j++) {
        // t = M^* P_j M. Use Hermitian symmetry, keeping all products exact.
        for (int r = 0; r < 8; r++)
            for (int s = 0; s <= r; s++) {
                G b;
                for (int k = 0; k < 8; k++) {
                    const G &x = a[k][r];
                    const G &y = a[j == 2 ? k : k ^ bit][s];
                    if ((!x.a && !x.b) || (!y.a && !y.b))
                        continue;
                    G v = x.bar() * y;
                    if (j == 1)
                        v = k & bit ? G(-v.b, v.a) : G(v.b, -v.a);
                    if (j == 2 && (k & bit))
                        v = -v;
                    b = b + v;
                }
                t[j][r][s] = b;
                t[j][s][r] = b.bar();
            }
        G h[2][2];
        for (int r = 0; r < 2; r++)
            for (int s = 0; s < 2; s++)
                for (int k = 0; k < 8; k++)
                    if (!(k & bit))
                        h[r][s] = h[r][s] + t[j][k + r * bit][k + s * bit];
        vectors[j] = {2 * h[0][1].a, -2 * h[0][1].b, h[0][0].a - h[1][1].a};
        // Four times the part orthogonal to all one-site operators.
        for (int r = 0; r < 8; r++)
            for (int s = 0; s < 8; s++) {
                auto b = t[j][r][s].mul(4);
                if (!((r ^ s) & ~bit))
                    b = b - h[!!(r & bit)][!!(s & bit)];
                t[j][r][s] = std::move(b);
            }
    }
    Z gram[3][3], trace;
    for (int j = 0; j < 3; j++) {
        for (int k = 0; k <= j; k++) {
            Z a0;
            for (int r = 0; r < 8; r++)
                for (int s = 0; s < 8; s++) {
                    auto &x = t[j][r][s];
                    auto &y = t[k][r][s];
                    a0 += x.a * y.a + x.b * y.b;
                }
            gram[j][k] = gram[k][j] = a0;
        }
        trace += gram[j][j];
    }
    // For a local diagonal target the Gram matrix has spectrum (0,t,t).
    // The longest column of tr(G)I-2G gives a robust output direction.
    out = {0, 0, 1};
    Z best;
    for (int j = 0; j < 3; j++) {
        Dir col;
        for (int k = 0; k < 3; k++) {
            col[k] = -2 * gram[j][k];
            if (j == k)
                col[k] += trace;
        }
        Z a0 = norm(col);
        if (a0 > best) {
            out = std::move(col);
            best = std::move(a0);
        }
    }
    for (int k = 0; k < 3; k++) {
        in[k] = 0;
        for (int j = 0; j < 3; j++)
            in[k] += out[j] * vectors[j][k];
    }
    Z vi = norm(in);
    if (!vi)
        return false;
    // Residual squared on the integer grid is 2||M||_F^2 - 2||in||/||out||.
    // Require the physical residual <= 2^(-p-4).
    Z d = 2 * normgrid - (Z(1) << 80);
    return d <= 0 || (d * d * norm(out) <= 4 * vi);
}
static bool recognize(const M &a, long p, Axes &w) {
    if (!possible(a, p))
        return false;
    Z n;
    for (const auto &r : a)
        for (const auto &z : r)
            n += z.norm();
    for (int i = 0; i < 3; i++)
        if (!axes(a, 4 >> i, n, w.in[i], w.out[i]))
            return false;
    return true;
}
using namespace gate;
static V unit(const Dir &d) {
    return V{R::from(d[0]), R::from(d[1]), R::from(d[2])}.unit();
}
static C circle(const Z &x, const Z &y) {
    if (!x && !y)
        return C(R(1));
    R a = R::from(x), b = R::from(y);
    return C(a, b) / root(sq(a) + sq(b));
}
// Both square-root charts use a vector of length at least one. There is
// no division by a small imaginary part at a point near the branch cut.
static C split(const C &x) {
    bool neg = arf_sgn(arb_midref(x.a.v)) < 0;
    C y = neg ? C(R(1)) - x : C(R(1)) + x;
    y = y / root(norm2(y));
    return neg ? imul(y) : y;
}
static Word synthesize(const M &grid, long p, const Axes &w) {
    U in[3], out[3];
    for (int j = 0; j < 3; j++) {
        in[j] = basis(unit(w.in[j]));
        if (j)
            out[j] = basis(unit(w.out[j]));
    }
    // g^2 maps Z to -X. Complete the desired output axis with RY RZ.
    U g = mat(Q{1, -1, -1, 1} / R(2));
    const auto &d = w.out[0];
    C a = split(circle(-d[0], -d[2]));
    Z t = d[0] * d[0] + d[2] * d[2];
    R l = t ? root(R::from(t)) : R();
    R z = R::from(d[1]);
    C b = split(C(l, z) / root(sq(l) + sq(z)));
    U end = rot(1, a) * rot(2, b);
    out[0] = end * g * g;
    // Only seven diagonal entries are needed. The eighth follows from
    // determinant one. Extract the seven commuting Pauli rotations.
    C q[8];
    q[7] = C(R(1));
    A vl = kron(out[1], out[2]), vr = kron(in[1], in[2]);
    C u[8][8];
    for (int j = 0; j < 8; j++)
        for (int k = 0; k < 8; k++)
            u[j][k] = C(R::from(grid[j][k].a, -p - 44), R::from(grid[j][k].b, -p - 44));
    for (int j = 0; j < 7; j++) {
        C l[8], r[8];
        for (int i = 0; i < 8; i++) {
            l[i] = (out[0][i >> 2][j >> 2] * vl[i & 3][j & 3]).bar();
            r[i] = in[0][i >> 2][j >> 2] * vr[i & 3][j & 3];
        }
        C value;
        for (int i = 0; i < 8; i++) {
            C t;
            for (int k = 0; k < 8; k++)
                if (!zero(u[i][k]) && !zero(r[k]))
                    accum(t, u[i][k], r[k]);
            if (!zero(l[i]))
                accum(value, l[i], t);
        }
        C s = value / root(norm2(value));
        q[j] = split(split(split(s)));
        q[7] = q[7] * q[j].bar();
    }
    C zeta[8];
    for (int mask = 1; mask < 8; mask++) {
        zeta[mask] = C(R(1));
        for (int j = 0; j < 8; j++)
            zeta[mask] = zeta[mask] * (__builtin_parity(mask & j) ? q[j].bar() : q[j]);
    }
    C pi4(rt(), rt());
    U B = rot(1, pi4.bar()); // B Z B^* = X
    Word word;
    for (auto &row : word.B)
        for (auto &v : row)
            v = C(R(1));
    word.K[0] = {rot(2, zeta[4]) * in[0].dag(), B.dag() * rot(2, zeta[2]) * in[1].dag(),
                 rot(2, zeta[1]) * in[2].dag()};
    word.B[0][0] = pi4.bar();
    word.B[0][1] = zeta[5];
    word.K[1][1] = rot(2, zeta[6]) * B * rot(2, pi4);
    word.B[1][2] = zeta[7];
    word.K[2][1] = B.dag();
    word.B[2][0] = pi4;
    word.K[3][1] = B * rot(2, pi4.bar());
    word.B[3][2] = zeta[3];
    word.K[3][0] = g;
    word.K[5][0] = g;
    word.B[5][0] = pi4;
    word.B[7][0] = pi4.bar();
    word.K[8] = {end, out[1], out[2]};
    word.layer = 0;
    return word;
}
} // namespace diagonal
