"""Integer-only construction of the rational unitary in Appendix B.1.

For an arbitrary Gaussian rational matrix N/d use from_rational(N,d,p).
After grid rounding use proxy(grid,p), grid[i][j]=(real_numerator,imag_numerator),
where the common input denominator is 2**(p+44). Returns a Gaussian integer
matrix, a positive common denominator, and eight selected chart signs.
The caller provides the promised input accuracy. No floating arithmetic.
"""
import json
from math import prod
from typing import NamedTuple
from certify import P, I, V, Vc, inv

if not __debug__:
    raise RuntimeError("Run without -O")


class ZI(NamedTuple):
    re: int
    im: int = 0

    def __add__(x, y):
        return ZI(x.re+y.re, x.im+y.im)

    def __sub__(x, y):
        return ZI(x.re-y.re, x.im-y.im)

    def __mul__(x, y):
        return ZI(x.re*y.re-x.im*y.im, x.re*y.im+x.im*y.re)

    def scale(x, n):
        return ZI(x.re*n, x.im*n)

    def bar(x):
        return ZI(x.re, -x.im)

    def norm2(x):
        return x.re*x.re+x.im*x.im

    def residue(x, k):
        return (x.re+k*x.im) % P


zero, one = ZI(0), ZI(1)


def product(A, B):
    return [[sum((x*y for x, y in zip(a, b)), zero) for b in zip(*B)] for a in A]


def adjoint(A):
    return [[x.bar() for x in a] for a in zip(*A)]


def determinant(A):
    # Expand by the last selected row, reusing all subset minors.
    n = len(A)
    table = [one]
    for mask in range(1, 1 << n):
        i = mask.bit_count()-1
        value = zero
        sign = 1
        for j in range(n-1, -1, -1):
            if (mask >> j) & 1:
                value = value + (A[i][j]*table[mask ^ (1 << j)]).scale(sign)
                sign = -sign
        table.append(value)
    return table[-1]


def adjugate(A):
    def entry(i, j):
        sub = [row[:i]+row[i+1:] for row in A[:j]+A[j+1:]]
        return determinant(sub).scale((-1)**(i+j))
    return [[entry(i, j) for j in range(len(A))] for i in range(len(A))]


def round_in_class(x, r):
    return x + ((r-x+P//2) % P) - P//2


def coefficients(i, j):
    g = 192*V[i][j] % P
    h = 247*Vc[i][j] % P
    return (g+h)*inv(2) % P, (g-h)*inv(2*I) % P


def congruence(grid, S):
    def lift(i, j):
        r, s = coefficients(i, j)
        a, b = grid[i][j]
        return ZI(round_in_class(a << 10, S*r), round_in_class(b << 10, S*s))
    return [[lift(i, j) for j in range(8)] for i in range(8)]


def chart(C, S):
    rows, signs = [], []
    for i in range(8):
        def trial(sign):
            row = [x.scale(sign)+ZI(S if i == j else 0) for j, x in enumerate(C[i])]
            size = determinant([a[:i+1] for a in rows+[row]]).norm2()
            return (size, sign, row)
        size, sign, row = max(trial(-1), trial(1))
        assert size >= S**(2*(i+1))
        signs.append(sign)
        rows.append(row)
    return rows, signs


def proxy(grid, p):
    if not (isinstance(p, int) and p >= 1 and len(grid) == 8 and all(len(a) == 8 for a in grid)
            and all(len(x) == 2 and all(type(y) == int for y in x) for a in grid for x in a)):
        raise ValueError("Expected eight rows of eight integer pairs and a positive precision.")
    S = 1 << (p+54)
    M, signs = chart(congruence(grid, S), S)
    star = adjoint(M)
    gram = product(star, M)
    # X, z and the bracketed numerator below implement Xi, zeta, Upsilon.
    X = [[gram[i][j]+(star[i][j]-M[i][j]).scale(S)
          for j in range(8)] for i in range(8)]
    z = determinant(X)
    d = z.norm2()
    assert 0 < d < 1 << (32*p+1792) and d % P
    Y = product(product(M, adjugate(X)), star)
    mult = [z.bar()]*7+[z.scale(prod(signs))]
    num = [[(Y[i][j].scale(2)-(z if i == j else zero)).scale(signs[i])*mult[j]
            for j in range(8)] for i in range(8)]
    verify(num, d)
    return num, d, signs


def verify(N, d):
    assert product(adjoint(N), N) == [[ZI(d*d if i == j else 0) for j in range(8)] for i in range(8)]
    assert determinant(N) == ZI(d**8)
    for i in range(8):
        for j in range(8):
            assert (N[i][j].residue(I)-d*192*V[i][j]) % P == 0
            assert (N[i][j].residue(-I)-d*247*Vc[i][j]) % P == 0


def nearest_even(n, d):
    """Nearest integer to n/d, including negative values, ties to even."""
    k, r = divmod(n, d)
    return k + int(2*r > d or (2*r == d and k % 2 == 1))


def from_rational(N, d, p):
    """N is a matrix of Gaussian integers, each a pair of integer coordinates."""
    if type(d) is not int or d <= 0 or type(p) is not int or p < 1:
        raise ValueError("Expected a positive denominator and a positive precision.")
    S0 = 1 << (p+44)
    grid = [[ZI(nearest_even(S0*r, d), nearest_even(S0*s, d)) for r, s in row] for row in N]
    return proxy(grid, p)


def demo():
    # The 4 x 4 Walsh transform is tensored with a special unitary spin.
    # For the fourth example each row gets one of two conjugate phases.
    def dense(i, j):
        sign = (-1)**((i & j).bit_count()+(i & 1))
        return ZI(sign, sign*(-1)**i)

    assert [nearest_even(j, 2) for j in (-5, -3, -1, 1, 3, 5)] == [-2, -2, 0, 0, 2, 2]
    rows = []
    for p in (1, 32, 128):
        for tag, d0, entry in [
            ("identity", 1, lambda i,j: ZI(1 if i == j else 0)),
            ("balanced signs", 1, lambda i,j: ZI((-1)**i if i == j else 0)),
            ("Had4 tensor spin", 4, dense),
            ("dense non-dyadic", 20, lambda i,j: dense(i,j)*ZI(3, 4*(-1)**i))]:
            exact = [[entry(i,j) for j in range(8)] for i in range(8)]
            assert product(adjoint(exact), exact) == [[ZI(d0*d0 if i == j else 0)
                                                       for j in range(8)] for i in range(8)]
            assert determinant(exact) == ZI(d0**8)
            N, d, signs = from_rational(exact, d0, p)
            diff = sum((N[i][j].scale(d0)-exact[i][j].scale(d)).norm2()
                       for i in range(8) for j in range(8))
            assert diff << (2*(p+12)) < (d0*d)**2
            rows.append(dict(target=tag, precision=p, denominator_bits=d.bit_length(), signs=signs,
                             unitary=True, determinant_one=True, checked_both_residues=True,
                             within_proxy_tolerance=True))
    return rows


if __name__ == "__main__":
    print(json.dumps(demo(), indent=2))
