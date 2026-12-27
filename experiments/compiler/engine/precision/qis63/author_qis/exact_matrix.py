"""Deterministic small-matrix algebra over selected exact algebraic numbers.

The nullspace and spectral routines implement the exact branch of manuscript
Section 14.1: exact pivots, distinct characteristic roots, whole repeated-root
kernels, and positive-root orthonormalization.  No numerical eigensystem or
tolerance-based rank decision is used.
"""
from __future__ import annotations

from .exact_scalar import (Real, Complex, sqrt, real_roots, _coerce,
                           _CA, _backend, _C, _wrap, _UNDECIDED, canonicalize,is_deferred)

_NATIVE_MATRIX_CONTEXT = _backend.Mat(_CA) if _CA is not None else None


class Matrix:
    """A mutable exact matrix; a flat input sequence denotes a column vector."""

    def __init__(self, data=(), cols=None):
        if isinstance(data, Matrix):
            self._data = [row[:] for row in data._data]
            self.rows, self.cols = data.rows, data.cols
            return
        if isinstance(data, int):
            if cols is None:
                cols = data
            if data < 0 or cols < 0:
                raise ValueError("Matrix dimensions must be nonnegative")
            self.rows, self.cols = data, int(cols)
            self._data = [[Real(0) for _ in range(self.cols)]
                          for _ in range(self.rows)]
            return
        data = list(data)
        if data and not isinstance(data[0], (list, tuple)):
            data = [[entry] for entry in data]
        self.rows = len(data)
        self.cols = len(data[0]) if data else (int(cols) if cols is not None else 0)
        if any(len(row) != self.cols for row in data):
            raise ValueError("Matrix rows must have equal lengths")
        self._data = [[_coerce(entry) for entry in row] for row in data]

    @classmethod
    def column(cls, values):
        return cls([[v] for v in values])

    @classmethod
    def row(cls, values):
        return cls([list(values)])

    @property
    def shape(self):
        return self.rows, self.cols

    def copy(self):
        return Matrix(self)

    def _can_native(self):
        return not any(is_deferred(value) for value in self)

    def _native(self):
        return _NATIVE_MATRIX_CONTEXT([[_C(x._v) for x in row] for row in self._data])

    def _native_parts(self):
        """Real-block representation, retaining Section12 complex coordinates."""
        real=_NATIVE_MATRIX_CONTEXT([[_C(x.real._v) for x in row] for row in self._data])
        imag=_NATIVE_MATRIX_CONTEXT([[_C(x.imag._v) for x in row] for row in self._data])
        return real,imag

    @staticmethod
    def _from_native(value,rows,cols,real_entries=False):
        return Matrix([[_wrap(value[i,j],known_real=real_entries) for j in range(cols)]
                       for i in range(rows)],cols=cols)

    @staticmethod
    def _from_native_parts(real,imag,rows,cols):
        return Matrix([[Complex(Real._from_raw(real[i,j],checked=True),
                                Real._from_raw(imag[i,j],checked=True))
                        for j in range(cols)] for i in range(rows)],cols=cols)

    def tolist(self):
        return [row[:] for row in self._data]

    def __len__(self):
        return self.rows * self.cols

    def __iter__(self):
        for row in self._data:
            yield from row

    @staticmethod
    def _indices(index, length):
        if isinstance(index, slice):
            return list(range(length))[index]
        index = int(index)
        if index < 0:
            index += length
        if index < 0 or index >= length:
            raise IndexError("Matrix index out of range")
        return [index]

    def __getitem__(self, key):
        if not isinstance(key, tuple):
            if isinstance(key, slice):
                return Matrix(list(self)[key])
            key = int(key)
            if key < 0:
                key += len(self)
            if key < 0 or key >= len(self):
                raise IndexError("Matrix index out of range")
            return self._data[key // self.cols][key % self.cols]
        if len(key) != 2:
            raise IndexError("A matrix index needs two coordinates")
        ri = self._indices(key[0], self.rows)
        ci = self._indices(key[1], self.cols)
        if not isinstance(key[0], slice) and not isinstance(key[1], slice):
            return self._data[ri[0]][ci[0]]
        return Matrix([[self._data[i][j] for j in ci] for i in ri], cols=len(ci))

    def __setitem__(self, key, value):
        if not isinstance(key, tuple):
            index = int(key)
            if index < 0:
                index += len(self)
            if index < 0 or index >= len(self):
                raise IndexError("Matrix index out of range")
            self._data[index // self.cols][index % self.cols] = _coerce(value)
            return
        ri = self._indices(key[0], self.rows)
        ci = self._indices(key[1], self.cols)
        if not isinstance(key[0], slice) and not isinstance(key[1], slice):
            self._data[ri[0]][ci[0]] = _coerce(value)
            return
        value = as_matrix(value)
        if value.shape != (len(ri), len(ci)):
            raise ValueError("Slice assignment dimensions do not match")
        for a, i in enumerate(ri):
            for b, j in enumerate(ci):
                self._data[i][j] = value[a, b]

    @property
    def T(self):
        return Matrix([[self._data[i][j] for i in range(self.rows)]
                       for j in range(self.cols)], cols=self.rows)

    @property
    def H(self):
        return self.conjugate().T

    @property
    def real(self):
        return Matrix([[entry.real for entry in row] for row in self._data], cols=self.cols)

    @property
    def imag(self):
        return Matrix([[entry.imag for entry in row] for row in self._data], cols=self.cols)

    def conjugate(self):
        return Matrix([[entry.conjugate() for entry in row] for row in self._data], cols=self.cols)

    conj = conjugate

    def __neg__(self):
        return self * -1

    def __pos__(self):
        return self.copy()

    def __add__(self, other):
        if not isinstance(other, Matrix):
            if other == 0:
                return self.copy()
            return NotImplemented
        if self.shape != other.shape:
            raise ValueError("Matrix addition dimensions do not match")
        if (_NATIVE_MATRIX_CONTEXT is not None and self.rows and self.cols
                and self._can_native() and other._can_native()):
            try:
                real_entries=all(isinstance(x,Real) for x in self) and all(isinstance(x,Real) for x in other)
                if real_entries:
                    value=self._native()+other._native()
                    return self._from_native(value,self.rows,self.cols,True)
                ar,ai=self._native_parts();br,bi=other._native_parts()
                return self._from_native_parts(ar+br,ai+bi,self.rows,self.cols)
            except _UNDECIDED:
                pass
        return Matrix([[self[i, j] + other[i, j] for j in range(self.cols)]
                       for i in range(self.rows)], cols=self.cols)

    __radd__ = __add__

    def __sub__(self, other):
        if not isinstance(other, Matrix):
            if other == 0:
                return self.copy()
            return NotImplemented
        return self + (-other)

    def __rsub__(self, other):
        if other == 0:
            return -self
        return NotImplemented

    def __matmul__(self, other):
        other = as_matrix(other)
        if self.cols != other.rows:
            raise ValueError("Matrix multiplication dimensions do not match")
        if (_NATIVE_MATRIX_CONTEXT is not None and self.rows and self.cols and other.cols
                and self._can_native() and other._can_native()):
            # FLINT's exact Calcium matrix multiplication can use common-field
            # and common-denominator algorithms unavailable to scalar loops.
            # Rank/pivot/eigenbasis ordering remains the explicit code below.
            try:
                left_real=all(isinstance(x,Real) for x in self)
                right_real=all(isinstance(x,Real) for x in other)
                if left_real and right_real:
                    return self._from_native(self._native()*other._native(),
                                             self.rows,other.cols,True)
                if left_real:
                    ar=self._native();br,bi=other._native_parts()
                    real,imag=ar*br,ar*bi
                elif right_real:
                    ar,ai=self._native_parts();br=other._native()
                    real,imag=ar*br,ai*br
                else:
                    ar,ai=self._native_parts();br,bi=other._native_parts()
                    real,imag=ar*br-ai*bi,ar*bi+ai*br
                return self._from_native_parts(real,imag,self.rows,other.cols)
            except _UNDECIDED:
                # The exact scalar path supplies unlimited QQbar fallbacks.
                pass
        return Matrix([[sum((self[i, k] * other[k, j] for k in range(self.cols)), Real(0))
                        for j in range(other.cols)] for i in range(self.rows)], cols=other.cols)

    def __mul__(self, other):
        if isinstance(other, Matrix):
            return self @ other
        try:
            other = _coerce(other)
        except TypeError:
            return NotImplemented
        return Matrix([[entry * other for entry in row] for row in self._data], cols=self.cols)

    def __rmul__(self, other):
        if isinstance(other, Matrix):
            return other @ self
        return self * other

    def __truediv__(self, other):
        return self * (Real(1) / _coerce(other))

    def __pow__(self, exponent):
        if self.rows != self.cols:
            raise ValueError("Matrix powers require a square matrix")
        if not isinstance(exponent, int):
            raise TypeError("Matrix exponent must be an integer")
        if exponent < 0:
            return self.inverse() ** (-exponent)
        result = eye(self.rows)
        base = self
        while exponent:
            if exponent & 1:
                result = result @ base
            exponent >>= 1
            if exponent:
                base = base @ base
        return result

    def __eq__(self, other):
        return (isinstance(other, Matrix) and self.shape == other.shape
                and all(a == b for a, b in zip(self, other)))

    def __repr__(self):
        return "Matrix(" + repr(self._data) + ")"

    def is_zero(self):
        return all(entry.is_zero() for entry in self)

    def trace(self):
        if self.rows != self.cols:
            raise ValueError("Trace requires a square matrix")
        if _NATIVE_MATRIX_CONTEXT is not None and self.rows and self._can_native():
            try:
                if all(isinstance(self[i,i],Real) for i in range(self.rows)):
                    # Off-diagonal complex entries are irrelevant to trace;
                    # avoid constructing their composite native fields here.
                    diagonal=_NATIVE_MATRIX_CONTEXT([[_C(self[i,i]._v) if i==j else _C(0)
                                                       for j in range(self.cols)]
                                                      for i in range(self.rows)])
                    return _wrap(diagonal.trace(),known_real=True)
                ar,ai=self._native_parts()
                return Complex(Real._from_raw(ar.trace(),checked=True),
                               Real._from_raw(ai.trace(),checked=True))
            except _UNDECIDED:
                pass
        return sum((self[i, i] for i in range(self.rows)), Real(0))

    def det(self):
        if self.rows != self.cols:
            raise ValueError("Determinant requires a square matrix")
        if self.rows==2 and not self._can_native():
            return self[0,0]*self[1,1]-self[0,1]*self[1,0]
        if _NATIVE_MATRIX_CONTEXT is not None and self.rows and self._can_native():
            try:
                value=self._native().det()
                return _wrap(value,known_real=all(isinstance(x,Real) for x in self))
            except _UNDECIDED:
                pass
        a = self.copy()
        result = Real(1)
        for column in range(self.cols):
            pivot = next((row for row in range(column, self.rows)
                          if not a[row, column].is_zero()), None)
            if pivot is None:
                return Real(0)
            if pivot != column:
                a._data[pivot], a._data[column] = a._data[column], a._data[pivot]
                result = -result
            diagonal = a[column, column]
            result = result * diagonal
            for row in range(column + 1, self.rows):
                factor = a[row, column] / diagonal
                a[row, column] = 0
                for j in range(column + 1, self.cols):
                    a[row, j] = a[row, j] - factor * a[column, j]
        return result

    def rref(self):
        """Reduced row echelon form with first nonzero pivots in fixed order."""
        a = self.copy()
        pivot_row = 0
        pivots = []
        for column in range(self.cols):
            selected = next((r for r in range(pivot_row, self.rows)
                             if not a[r, column].is_zero()), None)
            if selected is None:
                continue
            if selected != pivot_row:
                a._data[selected], a._data[pivot_row] = a._data[pivot_row], a._data[selected]
            pivot = a[pivot_row, column]
            for j in range(column, self.cols):
                a[pivot_row, j] = a[pivot_row, j] / pivot
            for row in range(self.rows):
                if row == pivot_row:
                    continue
                factor = a[row, column]
                if factor.is_zero():
                    continue
                for j in range(column, self.cols):
                    a[row, j] = a[row, j] - factor * a[pivot_row, j]
            pivots.append(column)
            pivot_row += 1
            if pivot_row == self.rows:
                break
        return a, tuple(pivots)

    def rank(self):
        return len(self.rref()[1])

    def nullspace(self, *, verify_identities=True):
        a, pivots = self.rref()
        free = [j for j in range(self.cols) if j not in pivots]
        basis = []
        for column in free:
            vector = zeros(self.cols, 1)
            vector[column, 0] = 1
            for row, pivot in enumerate(pivots):
                vector[pivot, 0] = -a[row, column]
            if verify_identities and not (self @ vector).is_zero():
                raise ArithmeticError("Exact nullspace construction failed")
            basis.append(vector)
        return basis

    def inverse(self, *, verify_identities=True):
        if self.rows != self.cols:
            raise ValueError("Inverse requires a square matrix")
        n = self.rows
        augmented = hstack(self, eye(n))
        reduced, pivots = augmented.rref()
        if tuple(p for p in pivots if p < n) != tuple(range(n)):
            raise ZeroDivisionError("Exact matrix is singular")
        inverse = reduced[:, n:]
        if verify_identities and self @ inverse != eye(n):
            raise ArithmeticError("Exact inverse verification failed")
        return inverse

    inv = inverse

    def charpoly(self):
        """Characteristic polynomial in ascending coefficient order."""
        if self.rows != self.cols:
            raise ValueError("Characteristic polynomial requires a square matrix")
        n = self.rows
        if _NATIVE_MATRIX_CONTEXT is not None and n and self._can_native():
            try:
                polynomial=self._native().charpoly()
                real_entries=all(isinstance(x,Real) for x in self)
                return [_wrap(polynomial[j],known_real=real_entries) for j in range(n+1)]
            except _UNDECIDED:
                pass
        B = eye(n)
        descending = [Real(1)]
        for k in range(1, n + 1):
            AB = self @ B
            coefficient = -AB.trace() / k
            descending.append(coefficient)
            B = AB + coefficient * eye(n)
        return list(reversed(descending))

    def frobenius_squared(self):
        return Real(sum((entry.conjugate() * entry for entry in self), Real(0)))

    def frobenius_norm(self):
        return sqrt(self.frobenius_squared())


def as_matrix(value):
    return value if isinstance(value, Matrix) else Matrix(value)


def compact_matrix(value):
    """Exactly canonicalize each selected algebraic entry before field calculus."""
    value=as_matrix(value)
    return Matrix([[canonicalize(value[i,j]) for j in range(value.cols)]
                   for i in range(value.rows)],cols=value.cols)


def zeros(rows, cols=None):
    return Matrix(int(rows), int(rows if cols is None else cols))


def eye(n):
    result = zeros(n)
    for i in range(n):
        result[i, i] = 1
    return result


def diag(values):
    values = list(values)
    result = zeros(len(values))
    for i, value in enumerate(values):
        result[i, i] = value
    return result


def hstack(*matrices):
    matrices = [as_matrix(m) for m in matrices]
    if not matrices:
        return zeros(0, 0)
    if any(m.rows != matrices[0].rows for m in matrices):
        raise ValueError("Horizontal block row counts differ")
    return Matrix([[entry for m in matrices for entry in m._data[i]]
                   for i in range(matrices[0].rows)], cols=sum(m.cols for m in matrices))


def vstack(*matrices):
    matrices = [as_matrix(m) for m in matrices]
    if not matrices:
        return zeros(0, 0)
    if any(m.cols != matrices[0].cols for m in matrices):
        raise ValueError("Vertical block column counts differ")
    return Matrix([row[:] for m in matrices for row in m._data], cols=matrices[0].cols)


def block_diag(*matrices):
    matrices = [as_matrix(m) for m in matrices]
    result = zeros(sum(m.rows for m in matrices), sum(m.cols for m in matrices))
    row = column = 0
    for matrix in matrices:
        result[row:row + matrix.rows, column:column + matrix.cols] = matrix
        row += matrix.rows
        column += matrix.cols
    return result


def kron(*matrices):
    result = Matrix([[1]])
    for matrix in matrices:
        matrix = as_matrix(matrix)
        result = Matrix([[result[i, j] * matrix[k, l]
                          for j in range(result.cols) for l in range(matrix.cols)]
                         for i in range(result.rows) for k in range(matrix.rows)])
    return result


def inner(left, right):
    left, right = as_matrix(left), as_matrix(right)
    if left.cols != 1 or right.cols != 1 or left.rows != right.rows:
        raise ValueError("Inner product requires matching column vectors")
    return (left.H @ right)[0, 0]


def orthonormalize(vectors, *, verify_identities=True):
    """Exact Gram--Schmidt, skipping only vectors that are exactly zero."""
    basis = []
    for original in vectors:
        vector = as_matrix(original).copy()
        if vector.cols != 1:
            raise ValueError("Orthonormalization requires column vectors")
        for previous in basis:
            vector = vector - previous * inner(previous, vector)
        norm_squared = Real(inner(vector, vector))
        if norm_squared.is_zero():
            continue
        if norm_squared.sign() < 0:
            raise ArithmeticError("A squared norm became negative")
        vector = vector / sqrt(norm_squared)
        first = next(entry for entry in vector if not entry.is_zero())
        vector = vector * (first.conjugate() / abs(first))
        if verify_identities and inner(vector, vector) != 1:
            raise ArithmeticError("Exact vector normalization failed")
        basis.append(vector)
    if verify_identities:
        for i, left in enumerate(basis):
            for j, right in enumerate(basis):
                if inner(left, right) != int(i == j):
                    raise ArithmeticError("Exact orthonormal basis verification failed")
    return basis


def hermitian_eigenspaces(matrix, *, verify_identities=True, progress=None):
    """Sorted exact eigenvalues and complete orthonormal bases, order at most four.

    Each returned item is ``(Real eigenvalue, [column Matrix, ...])``. Repeated
    roots are handled as a single full kernel, independently of spectral gaps.
    With ``verify_identities=False`` the caller supplies the Hermitian premise;
    dense reconstructions are omitted, while all root, pivot, zero, positive
    normalization and multiplicity decisions are unchanged. The optional
    callback receives ``(event, data)`` and never participates in decisions.
    """
    matrix = as_matrix(matrix)
    if matrix.rows != matrix.cols or matrix.rows > 4:
        raise ValueError("Exact spectral routine requires a square matrix of order <=4")
    if verify_identities and matrix != matrix.H:
        raise ValueError("Exact Hermitian matrix required")
    def event(name,**data):
        if progress is not None:progress(name,data)
    event('spectral_characteristic_polynomial_started',order=matrix.rows)
    coefficients=matrix.charpoly()
    event('spectral_characteristic_polynomial_completed',order=matrix.rows)
    roots = real_roots(coefficients)
    event('spectral_exact_roots_completed',distinct_roots=len(roots))
    if sum(multiplicity for _, multiplicity in roots) != matrix.rows:
        raise ArithmeticError("Hermitian characteristic roots were not all real")
    result = []
    for index,(eigenvalue, multiplicity) in enumerate(roots):
        event('spectral_kernel_started',root_index=index,multiplicity=multiplicity)
        shifted = matrix - eigenvalue * eye(matrix.rows)
        kernel = shifted.nullspace(verify_identities=verify_identities)
        if len(kernel) != multiplicity:
            raise ArithmeticError("Whole eigenspace dimension does not match exact multiplicity")
        event('spectral_kernel_completed',root_index=index,dimension=len(kernel))
        basis = orthonormalize(kernel,verify_identities=verify_identities)
        event('spectral_normalization_completed',root_index=index,dimension=len(basis))
        if len(basis) != multiplicity:
            raise ArithmeticError("Exact eigenspace lost a basis vector")
        if verify_identities:
            for vector in basis:
                if matrix @ vector != eigenvalue * vector:
                    raise ArithmeticError("Exact eigenvector identity failed")
        result.append((eigenvalue, basis))
    return result


def hermitian_eigh(matrix, *, verify_identities=True, progress=None):
    """Return repeated sorted eigenvalues and the exact unitary column matrix."""
    spaces = hermitian_eigenspaces(matrix,verify_identities=verify_identities,progress=progress)
    values, vectors = [], []
    for value, basis in spaces:
        for vector in basis:
            values.append(value)
            vectors.append(vector)
    return values, hstack(*vectors)


real_symmetric_eigh = hermitian_eigh


def positive_sqrt(matrix, inverse=False, *, verify_identities=True, progress=None):
    """Positive Hermitian square root, or inverse root for positive definite input."""
    matrix = as_matrix(matrix)
    values, vectors = hermitian_eigh(matrix,verify_identities=verify_identities,progress=progress)
    transformed = []
    for value in values:
        if value.sign() < 0 or (inverse and value.is_zero()):
            raise ValueError("Positive (definite for inverse) Hermitian input required")
        transformed.append(1 / sqrt(value) if inverse else sqrt(value))
    return vectors @ diag(transformed) @ vectors.H

