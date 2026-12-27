"""Small exact-arithmetic vocabulary for the manuscript's matrix formulas.

This is not a numerical mpmath context. Every scalar is algebraic, every zero
test is exact, and no working precision or approximate comparison is exposed.
The vocabulary keeps the displayed recovery formulas readable during the port.
"""
from .exact_scalar import Real, Complex, sqrt
from .exact_matrix import Matrix


class ExactArithmetic:
    j = Complex(0, 1)
    mpf = staticmethod(Real)
    mpc = staticmethod(Complex)

    @staticmethod
    def matrix(value, columns=None):
        if isinstance(value, int):
            return ExactArithmetic.zeros(value, value if columns is None else columns)
        return Matrix(value)

    @staticmethod
    def eye(n):
        return Matrix([[int(i == j) for j in range(n)] for i in range(n)])

    @staticmethod
    def zeros(rows, columns=None):
        columns = rows if columns is None else columns
        return Matrix([[0 for _ in range(columns)] for _ in range(rows)])

    @staticmethod
    def diag(values):
        values = list(values)
        return Matrix([[values[i] if i == j else 0 for j in range(len(values))]
                       for i in range(len(values))])

    @staticmethod
    def re(value):
        return value.real if isinstance(value, (Real, Complex)) else Real(value)

    @staticmethod
    def im(value):
        return value.imag if isinstance(value, (Real, Complex)) else Real(0)

    @staticmethod
    def conj(value):
        return value.conjugate() if hasattr(value, 'conjugate') else value

    sqrt = staticmethod(sqrt)

    @staticmethod
    def det(value):
        return Matrix(value).det()

    @staticmethod
    def fsum(values):
        return sum(values, Real(0))

    @staticmethod
    def fprod(values):
        out = Complex(1)
        for value in values:
            out = out * value
        return out


ar = ExactArithmetic()
