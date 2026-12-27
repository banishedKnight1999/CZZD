"""Exact algebraic helpers and the manuscript's signed two-qubit KAK.

Every scalar decision is performed in the selected algebraic embedding supplied
by :mod:`exact_scalar`.  No floating-point tolerance, eigenvalue clustering, or
coefficient trimming is used.  Repeated eigenvalues are processed as whole
kernels.  Circle coordinates, quaternion signs, and any input U(4) scalar phase
remain explicit; no angle or inverse trigonometric evaluation is required.

Conventions: q(w,v) = w I + i v.sigma, positive exponential, first qubit MSB.
The exact KAK implementation is manuscript Section 14.4, equations 14.12–14.18.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import permutations

from .exact_scalar import Real, Complex, sqrt, sqrt_nonnegative, real_from_identity, real_roots
from .exact_matrix import Matrix, hermitian_eigenspaces, compact_matrix, orthonormalize
from .exact_kernel import joint_field_orthonormal_nullspace
from .exact_joint import JointRealField
from .exact_pole import (special_unitary_four_invariants,
    cayley_inverse_norm_numerator,special_unitary_cayley_adjugate,
    special_unitary_cayley_polynomial)
from .exact_interval import certified_real_sign,certified_unit_product_sign
from .exact_diagonal_spectrum import diagonal_eigenspaces
from .exact_unit_columns import coordinate_unit_left_columns
from .exact_squared_columns import coordinate_positive_left_columns
from .exact_native_columns import native_positive_left_columns
from .exact_retained_local_lift import source_local_lift_retained


def as_matrix(a):
    """Copy an exact matrix, accepting nested exact/rational scalar data."""
    return Matrix(a.tolist() if hasattr(a, "tolist") else a)


def eye(n):
    return Matrix([[int(i == j) for j in range(n)] for i in range(n)])


def zeros(rows, cols=None):
    return Matrix([[0] * (rows if cols is None else cols) for _ in range(rows)])


def matrix_from_function(rows, cols, function):
    return Matrix([[function(i, j) for j in range(cols)] for i in range(rows)])


def real(x):
    return x.real if isinstance(x, (Real, Complex)) else Real(x)


def imag(x):
    return x.imag if isinstance(x, (Real, Complex)) else Real(0)


def conj(x):
    return x.conjugate() if isinstance(x, (Real, Complex)) else Real(x)


I = Complex(0, 1)
I2 = eye(2)
X = Matrix([[0, 1], [1, 0]])
Y = Matrix([[0, -I], [I, 0]])
Z = Matrix([[1, 0], [0, -1]])
PAULI = (X, Y, Z)


def dagger(a):
    return as_matrix(a).H


def trace(a):
    a = as_matrix(a)
    return sum((a[j, j] for j in range(min(a.rows, a.cols))), Complex(0))


def abs2(x):
    z = x if isinstance(x, (Real, Complex)) else Real(x)
    if isinstance(z, Real):
        return z * z
    return real_from_identity(z.conjugate() * z,
                              identity='complex conjugate product is real and nonnegative')


def frob_squared(a):
    a = as_matrix(a)
    return sum((abs2(a[i, j]) for i in range(a.rows) for j in range(a.cols)), Real(0))


def frob(a):
    return sqrt_nonnegative(frob_squared(a), identity='sum of complex absolute squares')


def kron(*args):
    out = Matrix([[1]])
    for a in args:
        a = as_matrix(a)
        previous = out
        out = matrix_from_function(out.rows * a.rows, out.cols * a.cols,
            lambda i, j: previous[i // a.rows, j // a.cols] * a[i % a.rows, j % a.cols])
    return out


def _entries(v):
    if isinstance(v, Matrix):
        if v.cols != 1 and v.rows != 1:
            raise ValueError("a vector must have one row or one column")
        return [v[i, 0] for i in range(v.rows)] if v.cols == 1 else [v[0, i] for i in range(v.cols)]
    return list(v)


def dot(a, b):
    a, b = _entries(a), _entries(b)
    if len(a) != len(b):
        raise ValueError("vector dimensions differ")
    return sum((x * y for x, y in zip(a, b)), Real(0))


def cross(a, b):
    a, b = _entries(a), _entries(b)
    if len(a) != 3 or len(b) != 3:
        raise ValueError("cross product requires three-vectors")
    return Matrix([a[1] * b[2] - a[2] * b[1],
                   a[2] * b[0] - a[0] * b[2],
                   a[0] * b[1] - a[1] * b[0]])


def unit(v, default=None):
    values = _entries(v)
    n2 = sum((abs2(x) for x in values), Real(0))
    if n2 == 0:
        if default is None:
            raise ValueError("cannot normalize an exactly zero vector")
        return unit(default)
    norm = sqrt_nonnegative(n2, identity='sum of absolute coordinate squares')
    return Matrix([x / norm for x in values])


def quat_matrix(q):
    w, x, y, z = _entries(q)
    return Matrix([[w + I * z, y + I * x], [-y + I * x, w - I * z]])


def matrix_quat(a, known_quaternion=False):
    a = as_matrix(a)
    if (a.rows, a.cols) != (2, 2):
        raise ValueError("a quaternion matrix must be 2 by 2")
    if known_quaternion:
        # These combinations are real for w I+i(xX+yY+zZ); the typing step
        # retains the complete exact value and does not project an arbitrary
        # matrix onto the quaternion subspace.
        coordinates = [trace(a) / 2, (a[0, 1] + a[1, 0]) / (2 * I),
                       (a[0, 1] - a[1, 0]) / 2,
                       (a[0, 0] - a[1, 1]) / (2 * I)]
        return Matrix([real_from_identity(c, identity='real quaternion matrix coordinate')
                       for c in coordinates])
    return Matrix([real(trace(a)) / 2,
                   imag(a[0, 1] + a[1, 0]) / 2,
                   real(a[0, 1] - a[1, 0]) / 2,
                   imag(a[0, 0] - a[1, 1]) / 2])


def quat_mul(a, b):
    a, b = _entries(a), _entries(b)
    av, bv = a[1:], b[1:]
    c = _entries(cross(av, bv))
    return Matrix([a[0] * b[0] - dot(av, bv)] +
                  [a[0] * bv[j] + b[0] * av[j] - c[j] for j in range(3)])


def pauli_axis(v):
    values = _entries(v)
    if len(values) != 3:
        raise ValueError("a Bloch axis must have three entries")
    return sum((values[j] * PAULI[j] for j in range(3)), zeros(2))


def axis_from_matrix(a, known_hermitian=False):
    a = as_matrix(a)
    if known_hermitian:
        return Matrix([real_from_identity(trace(a * p) / 2,
                        identity='trace product of Hermitian Pauli matrices is real')
                       for p in PAULI])
    return Matrix([real(trace(a * p)) / 2 for p in PAULI])


def circle(z):
    z = Complex(z)
    n2 = abs2(z)
    if n2 == 0:
        raise ValueError("zero has no circle direction")
    return z / sqrt_nonnegative(n2, identity='nonzero complex absolute square')


def circle_sqrt(z):
    """Principal root of a supplied unit circle; the exact -1 maps to +i.

    Unit modulus is the caller's algebraic invariant. Unlike the numerical
    reference this exact operation does not re-normalize that known unit norm.
    Use ``circle`` first when the input is merely a nonzero direction.
    """
    z = Complex(z)
    if certified_real_sign(z.real+1)==0:
        return I
    a = sqrt_nonnegative((1 + z.real) / 2, identity='unit circle has real part at least -1')
    return Complex(a, z.imag / (2 * a))


def pair_circle(x, y):
    """The source pair convention: an exactly zero pair maps to 1."""
    x, y = Real(x), Real(y)
    n2 = x * x + y * y
    return Complex(1) if n2 == 0 else Complex(x, y) / sqrt_nonnegative(n2, identity='sum of two real squares')


def rotation(p, z):
    """Rotation for an involution and an exact unit-circle coordinate."""
    p, z = as_matrix(p), Complex(z)
    return z.real * eye(p.rows) + I * z.imag * p


def axis_to_su2(v, known_unit=False):
    """Return exact B sending Z to the normalized Bloch direction.

    ``known_unit=True`` is for axes already normalized by the construction and
    omits a redundant norm square root. The default accepts any nonzero real
    direction and normalizes it first.
    """
    x, y, z = [real(t) for t in _entries(v if known_unit else unit(v))]
    if z >= 0:
        a = sqrt_nonnegative((1 + z) / 2, identity='nonnegative north chart Bloch coordinate')
        b = Complex(x, y) / (2 * a)
    else:
        b = sqrt_nonnegative((1 - z) / 2, identity='positive south chart Bloch coordinate')
        a = Complex(x, -y) / (2 * b)
    return Matrix([[a, -conj(b)], [b, conj(a)]])


def tri_matrix(a, b, x, y, z):
    return (rotation(kron(Z, pauli_axis(a), I2), x)
            * rotation(kron(Z, I2, pauli_axis(b)), y)
            * rotation(kron(I2, pauli_axis(a), pauli_axis(b)), z))


def block_diag(*blocks):
    blocks = [as_matrix(x) for x in blocks]
    rows, cols = sum(x.rows for x in blocks), sum(x.cols for x in blocks)
    values = [[Complex(0) for _ in range(cols)] for _ in range(rows)]
    i = j = 0
    for a in blocks:
        for r in range(a.rows):
            for c in range(a.cols):
                values[i + r][j + c] = a[r, c]
        i += a.rows
        j += a.cols
    return Matrix(values)


def _first_largest(values):
    """First maximum under exact comparisons, including an exact tie."""
    if not values:
        raise ValueError("empty candidate list")
    best = 0
    for j in range(1, len(values)):
        if values[j] > values[best]:
            best = j
    return best


def _orthogonal_orientation(matrix, verify_identity=False):
    """Exact determinant sign from rational enclosures of an orthogonal matrix.

    The caller supplies the established orthogonality premise, so det O is
    exactly +1 or -1. Each entry interval is proved by an exact algebraic floor;
    the Leibniz interval contains the complete determinant. Strict separation
    from zero therefore proves the source sign without multiplying different
    column-normalization radicals in an algebraic compositum. Refinement has
    no tolerance or resource cutoff and terminates because det O is nonzero.
    """
    matrix=as_matrix(matrix)
    if matrix.shape!=(4,4):
        raise ValueError('The signed KAK orientation matrix must have order four')
    terms=[]
    for perm in permutations(range(4)):
        sign=-1 if sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))%2 else 1
        terms.append((perm,sign))
    bits=8
    while True:
        entries=[[real_from_identity(matrix[i,j],identity='orthogonal eigenbasis is real').interval(bits)
                  for j in range(4)] for i in range(4)]
        lower=upper=Fraction(0)
        for perm,sign in terms:
            lo=hi=Fraction(1)
            for i,j in enumerate(perm):
                a,b=entries[i][j]
                products=(lo*a,lo*b,hi*a,hi*b)
                lo,hi=min(products),max(products)
            if sign<0:lo,hi=-hi,-lo
            lower+=lo;upper+=hi
        if lower>0:
            orientation=1;break
        if upper<0:
            orientation=-1;break
        bits*=2
    if verify_identity and matrix.det()!=orientation:
        raise ArithmeticError('The proved orthogonal orientation disagrees with the exact determinant')
    return orientation,{'method':'exact_rational_determinant_sign_enclosure',
        'orthogonality_premise_supplied':True,'entry_interval_bits':bits,
        'determinant_interval':(lower,upper),'exact_sign':orientation,
        'strict_separation_from_zero':True,'tolerance_used':False}


def real_symmetric_eigh(a, return_multiplicities=False, verify_identities=True, progress=None,
                        kernel_matrix=None, joint_field=False,return_raw_columns=False,
                        prescribed_polynomial=None,explicit_radical_roots=False,
                        evaluation_record=None,joint_kernel_pencil=None,
                        native_column_data=None):
    """Exact sorted spectrum; repeated eigenspaces are full exact kernels.

    An optional prescribed polynomial is the identical monic characteristic
    polynomial, evaluated through a source matrix identity. Debug mode checks
    its coefficients against the expanded matrix polynomial. The exact root
    ordering/multiplicities and original shifted kernels are unchanged.
    """
    a = as_matrix(a)
    if a.rows != a.cols or (verify_identities and frob_squared(a - a.T) != 0):
        raise ValueError("matrix is not symmetric")
    if verify_identities and any(imag(a[i, j]) != 0 for i in range(a.rows) for j in range(a.cols)):
        raise ValueError("matrix is not real")
    native_choices=[]
    native_numerators=[]
    native_components=[]
    if native_column_data is not None:
        native_column_data.clear()
    pencil_matrix=pencil_linear=None
    if joint_kernel_pencil is not None:
        if not joint_field:
            raise ValueError('A shared-field pencil requires the shared-field kernel backend')
        pencil_matrix=as_matrix(joint_kernel_pencil['matrix'])
        pencil_linear=as_matrix(joint_kernel_pencil['linear'])
        pencil_scalar=Real(joint_kernel_pencil['common_scalar'])
        if pencil_matrix.shape!=a.shape or pencil_linear.shape!=a.shape:
            raise ValueError('The homogeneous kernel pencil has incompatible dimensions')
        if certified_real_sign(pencil_scalar)==0:
            raise ValueError('The homogeneous kernel common scalar must be nonzero')
        if verify_identities and (frob_squared(pencil_matrix-pencil_scalar*a)!=0
                or frob_squared(pencil_linear-pencil_scalar*eye(a.rows))!=0):
            raise ArithmeticError('The supplied pencil is not the declared common multiple of the source shift')
    polynomial=None
    if prescribed_polynomial is not None:
        polynomial=[Real(x) for x in prescribed_polynomial]
        if len(polynomial)!=a.rows+1 or polynomial[-1]!=1:
            raise ValueError('The prescribed monic characteristic polynomial has wrong degree')
        if verify_identities and polynomial!=a.charpoly():
            raise ArithmeticError('Prescribed scalar characteristic polynomial differs from the matrix')
    diagonal=diagonal_eigenspaces(a,verify_identities=verify_identities,progress=progress)
    if diagonal is not None:
        spaces=diagonal['spaces']
        native_choices=diagonal['basis_coordinate_choices']
        native_numerators=diagonal['numerators']
        if evaluation_record is not None:
            evaluation_record.update(diagonal['evidence'])
            evaluation_record['prescribed_polynomial_dense_identity_checked']=bool(
                prescribed_polynomial is not None and verify_identities)
    elif (kernel_matrix is None and not joint_field and prescribed_polynomial is None
            and not explicit_radical_roots):
        spaces=hermitian_eigenspaces(a,verify_identities=verify_identities,progress=progress)
        if evaluation_record is not None:
            evaluation_record.update(method='exact_general_hermitian_whole_kernels')
    else:
        # A callback, when supplied, gives exactly the same RREF as A-tI.
        # The joint-field path evaluates the original Cayley A-tI only after
        # its coefficients and selected root have exact common embeddings.
        # Both are representation changes. The original
        # characteristic polynomial, ordered roots and full multiplicities
        # are unchanged, as are the canonical free-column kernel vectors.
        def event(name,**data):
            if progress is not None:progress('spectral_'+name,data)
        event('characteristic_polynomial_started',order=a.rows)
        if polynomial is None:
            polynomial=a.charpoly()
        event('characteristic_polynomial_completed',order=a.rows)
        roots=real_roots(polynomial,progress=(None if progress is None else
            lambda name,data:progress('spectral_root_'+name,data)),
            explicit_radical_roots=bool(explicit_radical_roots))
        if sum(m for _,m in roots)!=a.rows:
            raise ArithmeticError('Real symmetric characteristic roots were not all real')
        event('exact_roots_completed',distinct_roots=len(roots))
        spaces=[]
        for root_index,(eigenvalue,multiplicity) in enumerate(roots):
            event('kernel_started',root_index=root_index,multiplicity=multiplicity,
                  evaluation=('nonzero_common_scalar_Cayley_pencil' if pencil_matrix is not None else
                              'original_cayley_shift_in_joint_selected_field' if joint_field
                              else 'homogeneous_row_equivalent_matrix'))
            if joint_field:
                basis,proof,components=joint_field_orthonormal_nullspace(
                    a if pencil_matrix is None else pencil_matrix,shift=eigenvalue,
                    linear=pencil_linear,progress=(
                    None if progress is None else lambda name,data:progress('spectral_'+name,data)),
                    with_evidence=True,with_components=True)
                native_choices.append(proof['basis_coordinate_choices'])
                native_numerators.append(components['numerators'])
                native_components.append(components)
                if len(basis)!=multiplicity:
                    raise ArithmeticError('Whole joint-field kernel has wrong multiplicity')
                event('kernel_completed',root_index=root_index,dimension=len(basis))
            else:
                shifted=(a-eigenvalue*eye(a.rows) if kernel_matrix is None
                         else as_matrix(kernel_matrix(eigenvalue)))
                kernel=shifted.nullspace(verify_identities=verify_identities)
                if len(kernel)!=multiplicity:
                    raise ArithmeticError('Whole homogeneous kernel has wrong multiplicity')
                if verify_identities and any(imag(x)!=0 for vector in kernel for x in vector):
                    raise ArithmeticError('Row-equivalent real kernel acquired an imaginary coordinate')
                kernel=[Matrix([real_from_identity(x,
                    identity='canonical RREF equals that of the real symmetric Cayley shift')
                    for x in vector]) for vector in kernel]
                event('kernel_completed',root_index=root_index,dimension=len(kernel))
                basis=orthonormalize(kernel,verify_identities=verify_identities)
            if len(basis)!=multiplicity:
                raise ArithmeticError('Whole homogeneous kernel lost a normalized vector')
            if verify_identities and any(frob_squared(a*vector-eigenvalue*vector)!=0 for vector in basis):
                raise ArithmeticError('Homogeneous kernel failed the original Cayley eigenproblem')
            event('normalization_completed',root_index=root_index,dimension=len(basis))
            spaces.append((eigenvalue,basis))
        if evaluation_record is not None:
            evaluation_record.update(method=('original_Cayley_shift_in_verified_selected_field' if joint_field
                                              else 'original_or_row_equivalent_canonical_shift'),
                whole_repeated_eigenspaces=True,
                prescribed_polynomial_dense_identity_checked=bool(
                    prescribed_polynomial is not None and verify_identities),
                explicit_radical_roots_requested=bool(explicit_radical_roots))
            if pencil_matrix is not None:
                evaluation_record.update(method='nonzero_common_scalar_source_kernel_pencil',
                    common_scalar_nonzero_checked=True,
                    common_scalar_identity_dense_checked=bool(verify_identities),
                    original_A_eigenvector_residual_checked=bool(verify_identities),
                    same_unique_RREF_free_columns_and_positive_normalization=True)
    values, columns, multiplicities, raw_columns = [], [], [], []
    for space_index,(eigenvalue,basis) in enumerate(spaces):
        multiplicities.append(len(basis))
        for basis_index,vector in enumerate(basis):
            v = [real(x) for x in _entries(vector)]
            raw=([real(x) for x in _entries(native_numerators[space_index][basis_index])]
                 if joint_field else list(v))
            if joint_field:
                choice=native_choices[space_index][basis_index]
                if not choice['basis_coordinates_real']:
                    raise ArithmeticError('Original real Cayley kernel has nonreal coordinates')
                pivot=choice['first_largest_squared_coordinate_index']
                sign=choice['largest_coordinate_real_sign']
                if sign not in (-1,1):
                    raise ArithmeticError('Largest exact eigenvector coordinate is zero')
                if verify_identities and (pivot!=_first_largest([x*x for x in v])
                                           or v[pivot].sign()!=sign):
                    raise ArithmeticError('Native largest-coordinate convention changed')
            else:
                pivot=_first_largest([x*x for x in v])
                sign=v[pivot].sign()
            if sign<0:
                v = [-x for x in v]
                raw=[-x for x in raw]
            if native_column_data is not None:
                if native_components:
                    components=native_components[space_index]
                    pairs=[tuple(pair) for pair in components['native_numerators'][basis_index]]
                    if any(not imaginary.is_zero() for _,imaginary in pairs):
                        raise ArithmeticError('A retained real source kernel has a nonreal native coordinate')
                    if sign<0:pairs=[(-realpart,-imaginary) for realpart,imaginary in pairs]
                    record={'native_context':components['native_context'],
                            'native_numerator':pairs,
                            'original_positive_norm':components['positive_norms'][basis_index],
                            'original_positive_norm_identity':
                                'The original complete-kernel Gram-Schmidt constructor returns basis_j = raw_j / nu_j with nu_j the selected strictly positive norm. Later largest-coordinate and orientation sign flips do not change nu_j.',
                            'source_largest_coordinate_sign':sign,
                            'source_orientation_sign':1,
                            'same_original_raw_numerator':True}
                    if verify_identities and any(
                            components['native_context'].scalar(pair)!=coordinate
                            for pair,coordinate in zip(pairs,raw)):
                        raise ArithmeticError('Native source numerator did not follow the largest-coordinate sign')
                    native_column_data.append(record)
                else:
                    # The structural diagonal branch already supplies exact
                    # rational standard columns; its existing rational route
                    # requires no ambient algebraic-field provenance.
                    native_column_data.append(None)
            values.append(Real(eigenvalue))
            columns.append(v)
            raw_columns.append(raw)
    if len(columns) != a.rows:
        raise ArithmeticError("exact kernels did not span the spectral space")
    if progress is not None:
        progress('spectral_eigenbasis_signs_completed',{'columns':len(columns),
                  'native_common_positive_norm_canceled':bool(joint_field)})
    o = matrix_from_function(a.rows, a.rows, lambda i, j: columns[j][i])
    if verify_identities and frob_squared(o.T * o - eye(a.rows)) != 0:
        raise ArithmeticError("exact eigenbasis is not orthogonal")
    if verify_identities and frob_squared(a * o - o * Matrix([[values[i] if i == j else 0 for j in range(a.rows)] for i in range(a.rows)])) != 0:
        raise ArithmeticError("exact eigenbasis does not diagonalize the matrix")
    result=(values,o,multiplicities) if return_multiplicities else (values,o)
    if return_raw_columns:
        result+=(matrix_from_function(a.rows,a.rows,lambda i,j:raw_columns[j][i]),)
    return result


def local_lift(a, verify_identities=True):
    """Signed SO(4) quaternion lift, using the first longest coefficient row."""
    basis = (I2, I * X, I * Y, I * Z)
    a = as_matrix(a)
    complex_coeff = [[trace(kron(basis[i], basis[j]).H * a) / 4 for j in range(4)] for i in range(4)]
    if verify_identities and any(imag(x) != 0 for row in complex_coeff for x in row):
        raise ArithmeticError("local lift coefficient matrix is not exactly real")
    coeff = Matrix([[(real(x) if verify_identities else
                      real_from_identity(x, identity='SO(4) quaternion lift has real coefficients'))
                     for x in row] for row in complex_coeff])
    lengths = [sum((real(coeff[i, j]) ** 2 for j in range(4)), Real(0)) for i in range(4)]
    pivot = _first_largest(lengths)
    if lengths[pivot] == 0:
        raise ArithmeticError("local lift has no nonzero coefficient row")
    row_norm = sqrt_nonnegative(lengths[pivot], identity='positive sum of coefficient row squares')
    b = Matrix([coeff[pivot, j] / row_norm for j in range(4)])
    av = coeff * b
    first, second = quat_matrix(av), quat_matrix(b)
    if verify_identities and frob_squared(kron(first, second) - a) != 0:
        raise ArithmeticError("signed local lift is not an exact tensor factorization")
    return first, second


def _diag(values):
    return Matrix([[values[i] if i == j else 0 for j in range(len(values))] for i in range(len(values))])


def _magic_basis_transform(matrix, inverse=False):
    """Exact change of basis using Gaussian-integer numerators and one /2.

    Bm=N/sqrt(2), so Bm.H U Bm=N.H U N/2. Keeping the common
    denominator outside both products prevents a redundant radical extension
    while evaluating precisely the matrix of equation14.12.
    """
    n = Matrix([[1, I, 0, 0], [0, 0, I, 1], [0, 0, I, -1], [1, -I, 0, 0]])
    matrix = as_matrix(matrix)
    return (n * matrix * n.H if inverse else n.H * matrix * n) / 2


def _adjugate4_and_determinant(matrix, known_symmetric=False):
    """Fixed minor formulas with no intermediate division or pivot choice."""
    a = as_matrix(matrix)
    if a.shape != (4, 4):
        raise ValueError('The fixed adjugate formula requires dimension four')
    def minor_det(excluded_row, excluded_column):
        rows=[j for j in range(4) if j!=excluded_row]
        columns=[j for j in range(4) if j!=excluded_column]
        p=[[a[i,j] for j in columns] for i in rows]
        return (p[0][0]*(p[1][1]*p[2][2]-p[1][2]*p[2][1])
                -p[0][1]*(p[1][0]*p[2][2]-p[1][2]*p[2][0])
                +p[0][2]*(p[1][0]*p[2][1]-p[1][1]*p[2][0]))
    entries=[[None for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(i if known_symmetric else 0,4):
            value=minor_det(j,i)
            if (i+j)%2:value=-value
            entries[i][j]=value
            if known_symmetric:entries[j][i]=value
    adjugate=Matrix(entries)
    determinant=sum((a[0,j]*adjugate[j,0] for j in range(4)),Complex(0))
    return adjugate,determinant


def _real_left_columns(action,raw_vectors,spectral_roots,progress=None):
    """Recover the same real O_L columns without canceled norm/root factors.

    ``action`` is a known positive multiple of Uc and each raw vector is a
    positive multiple of the corresponding signed O column. The source
    identity Uc O_j=w_j (O_L)_j implies that normalizing Re(action raw_j)
    with sign(Re w_j) gives exactly (O_L)_j. At Re w_j=0 the imaginary
    component and sign(Im w_j) give the identical selected column instead.
    Every branch and output sign is exact, including linked negative roots.
    """
    action,raw_vectors=as_matrix(action),as_matrix(raw_vectors)
    if action.shape!=(4,4) or raw_vectors.shape!=(4,4):
        raise ValueError('KAK real-column recovery requires two order-four matrices')
    choices=[]
    for root in spectral_roots:
        component='real' if root.real!=0 else 'imag'
        direction=(root.real if component=='real' else root.imag).sign()
        if direction==0:raise ArithmeticError('A unit spectral root has no nonzero component')
        choices.append((component,direction))
    coordinates={('vector',i,j):raw_vectors[i,j].real for i in range(4) for j in range(4)}
    for component in sorted(set(part for part,_ in choices)):
        coordinates.update({('action',component,i,j):
            (action[i,j].real if component=='real' else action[i,j].imag)
            for i in range(4) for j in range(4)})
    context=JointRealField(coordinates,progress=progress)
    zero=context.domain(0);columns=[]
    for j,(component,direction) in enumerate(choices):
        numerator=[sum((context.values['action',component,i,k]*context.values['vector',k,j]
                        for k in range(4)),zero) for i in range(4)]
        norm=sum((value*value for value in numerator),zero)
        if norm.is_zero():
            raise ArithmeticError('A selected nonzero spectral chart produced a zero real column')
        # A nonzero vector over the selected real field has strictly positive
        # squared norm. The exact QQbar principal root retains that branch.
        denominator=Real._from_raw(context.raw(norm).sqrt(),checked=True)
        columns.append([direction*context.export(value)/denominator for value in numerator])
        if progress is not None:progress('real_left_column_completed',{'column':j,'component':component,
            'linked_root_component_sign':direction})
    return matrix_from_function(4,4,lambda i,j:columns[j][i]),dict(context.evidence,
        method='source_real_spectral_columns_with_positive_norms_canceled',
        charts=[{'component':part,'linked_root_component_sign':sign} for part,sign in choices],
        source_spectral_order_preserved=True,source_linked_root_signs_preserved=True)


def _spectral_root_product_factors(circles,roots,multiplicities,
                                   verify_identities=True):
    """Factors of the literal root product, with repeated roots paired.

    Each whole eigenspace has one circle and one prescribed principal square
    root.  Thus w**m = circle**(m//2) * w**(m%2), including the -1 pole.
    Only evaluation changes; all four retained roots and their order remain.
    """
    if len(circles)!=len(roots) or sum(multiplicities)!=len(roots):
        raise ValueError('Spectral root groups have incompatible dimensions')
    if any(not isinstance(m,int) or m<=0 for m in multiplicities):
        raise ValueError('Spectral multiplicities must be positive integers')
    factors=[];start=0
    for multiplicity in multiplicities:
        z,w=circles[start],roots[start]
        if verify_identities and (w*w!=z or any(
                circles[j]!=z or roots[j]!=w
                for j in range(start,start+multiplicity))):
            raise ArithmeticError('Whole eigenspace does not share its principal root')
        factors.extend([z]*(multiplicity//2))
        if multiplicity%2:factors.append(w)
        start+=multiplicity
    return factors


def _grouped_spectral_root_product(circles,roots,multiplicities,
                                   verify_identities=True):
    """Exact literal-product reference for the source repeated-root identity."""
    factors=_spectral_root_product_factors(circles,roots,multiplicities,
                                          verify_identities=verify_identities)
    product=Complex(1)
    for factor in factors:product*=factor
    if verify_identities:
        literal=Complex(1)
        for root in roots:literal*=root
        if product!=literal:
            raise ArithmeticError('Repeated spectral-root pairing changed the product')
    return product,{'method':'pair_identical_principal_roots_within_whole_eigenspaces',
        'source_multiplicities':list(multiplicities),
        'paired_root_count':sum(2*(m//2) for m in multiplicities),
        'all_source_roots_retained_in_source_order':True,
        'literal_product_identity_checked':bool(verify_identities)}


def _cartan_circles_from_spectral_roots(circles,roots,multiplicities,
                                       principal_product_sign,verify_identities=True):
    """The original three principal circles, with proved repeats canceled.

    Only roots 0,1,2 occur in their defining products, so the prescribed flip
    of root3 has no effect here.  For two double eigenspaces, their cross
    product squared is the already proved pre-flip four-root sign.  Its value
    is consequently one of +/-1 or +/-i, selected by a certified enclosure.
    """
    if len(circles)!=4 or len(roots)!=4 or sum(multiplicities)!=4:
        raise ValueError('Cartan spectral data must have order four')
    if principal_product_sign not in (-1,1):
        raise ValueError('The principal spectral-root product must be a sign')
    cross_evidence=None
    if list(multiplicities)==[2,2]:
        factors=[roots[0],roots[2]]
        if principal_product_sign==-1:factors.insert(0,-I)
        direction,cross_evidence=certified_unit_product_sign(factors,
            sign_identity='Before the source last-root flip, the two whole double eigenspaces have roots (w0,w0,w2,w2). Hence (w0*w2)^2 equals the already certified principal four-root sign. Multiplication by -i converts the negative-square case into a sign product.',
            verify_identity=verify_identities,with_evidence=True)
        cross=Complex(direction) if principal_product_sign==1 else I*direction
        common=circle_sqrt(cross)
        result=(common,common,roots[0])
        method='two_double_eigenspaces_exact_cross_phase_and_retained_principal_root'
    else:
        groups=[]
        for index,multiplicity in enumerate(multiplicities):groups.extend([index]*multiplicity)
        products={};result=[]
        for first,second in ((0,2),(1,2),(0,1)):
            if groups[first]==groups[second]:
                # The same principal root squares to its spectral circle;
                # taking that circle's prescribed principal root returns it.
                result.append(roots[first])
            else:
                key=tuple(sorted((groups[first],groups[second])))
                if key not in products:products[key]=circle_sqrt(roots[first]*roots[second])
                result.append(products[key])
        result=tuple(result)
        method='same_eigenspace_principal_root_reuse_and_literal_cross_products'
    if verify_identities:
        literal=tuple(circle_sqrt(roots[i]*roots[j]) for i,j in ((0,2),(1,2),(0,1)))
        if result!=literal:
            raise ArithmeticError('Repeated eigenspace evaluation changed a principal Cartan circle')
    return result,{'method':method,'source_multiplicities':list(multiplicities),
        'pre_flip_principal_spectral_product_sign':principal_product_sign,
        'cross_phase_sign_proof':cross_evidence,
        'original_principal_root_identity_checked':bool(verify_identities),
        'source_last_root_flip_not_used_in_first_three_roots':True}


def signed_kak(h, verify_identities=True, known_special_unitary=False,
               compact_input=True, magic_symmetric_product=None, progress=None,
               left_action=None,left_action_scale_factors=(),known_real_spin_trace=False,
               left_action_unphased=None,left_action_unit_phase=None,
               left_action_scale_square=None,left_action_native=None):
    """Strict-phase algebraic KAK using the five-pole and linked-root rules.

    For SU(4) the returned ``scalar`` is exactly 1.  A general unitary input is
    first divided by a chosen fourth determinant root; that scalar is retained.
    ``reconstructed`` includes it.  No numerical diagnostic is used to accept a
    factor, choose a pole, split a kernel, or select a linked sign.
    With ``verify_identities=False`` the caller supplies the exact unitarity
    premise and redundant dense reconstructions are omitted; their result
    fields are ``None`` and the witness records that they were not evaluated.
    ``known_special_unitary=True`` uses the caller's exact SU(4) premise to
    retain scalar 1 without a redundant determinant. With dense verification
    enabled that premise is checked. ``compact_input`` changes only algebraic
    representation, never any pole, root, or kernel rule.
    A supplied ``magic_symmetric_product`` must equal Uc.T*Uc exactly; it is
    checked in debug mode. This permits evaluating that same matrix from a
    known factorization without introducing canceled half-root fields.
    ``left_action`` may be a declared positive multiple of the original input.
    Its positive factors and exact matrix identity are checked in debug mode;
    otherwise they are caller-supplied algebraic premises, recorded as such.
    It is used only in real-column normalization, where that common positive
    scale cancels. It does not alter S, its pole, eigenspaces, or linked roots.
    The optional unphased action metadata retains an exact unit scalar
    separately. For signed-coordinate raw kernels, this phase cancels only
    from squared magnitudes and remains in the source real-coordinate sign.
    ``left_action_native`` retains that positive source action and its scale
    square in a selected quadratic tower. The same raw columns are joined by
    verified base extension. Calcium retains the literal original linked-real
    coordinate divided by its positive source scale and raw-column norm.
    QQbar keeps the equivalent exact squared-magnitude/sign evaluation.
    Neither route canonically exports the full Apos matrix.
    ``known_real_spin_trace`` supplies the RIGHT constructor's exact zero
    imaginary spin trace identity. Only the representation of tr(S) is then
    replaced by its established real coordinate; debug checks the identity.
    """
    # A fixed exact representation change, not an approximation or a search:
    # compress expanded source expressions before characteristic-polynomial
    # construction, preserving the selected algebraic embedding entrywise.
    phase_metadata=(left_action_unphased,left_action_unit_phase,left_action_scale_square)
    if left_action_native is not None and (left_action is not None or
            any(value is not None for value in phase_metadata)):
        raise ValueError('Supply either a native source action or the exported action metadata')
    if any(value is not None for value in phase_metadata):
        if left_action is None or any(value is None for value in phase_metadata):
            raise ValueError('Unphased KAK action requires the action, unit phase and positive scale square together')
    original = as_matrix(h)
    if compact_input:
        if progress is not None:
            progress('input_compaction_started',{})
        original = compact_matrix(original)
        if progress is not None:
            progress('input_compaction_completed',{})
    if (original.rows, original.cols) != (4, 4):
        raise ValueError("signed_kak requires a 4 by 4 matrix")
    if verify_identities and frob_squared(original.H * original - eye(4)) != 0:
        raise ValueError("signed_kak requires an exactly unitary input")
    if known_special_unitary:
        if verify_identities and original.det() != 1:
            raise ValueError("declared SU(4) input has determinant different from one")
        scalar = Complex(1)
    else:
        determinant = original.det()
        scalar = Complex(1) if determinant == 1 else circle_sqrt(circle_sqrt(determinant))
    unscaled_magic_omitted=(magic_symmetric_product is not None
                           and (left_action is not None or left_action_native is not None)
                           and not verify_identities)
    if progress is not None:
        progress('magic_symmetric_product_started',{})
    uc = None if unscaled_magic_omitted else _magic_basis_transform(original*conj(scalar))
    if magic_symmetric_product is None:
        s = uc.T * uc
    else:
        s = as_matrix(magic_symmetric_product)
        if s.shape != (4, 4):
            raise ValueError('Supplied magic symmetric product must be 4 by 4')
        if verify_identities and frob_squared(s - uc.T * uc) != 0:
            raise ValueError('Supplied magic symmetric product is not Uc.T*Uc')
    if progress is not None:
        progress('magic_symmetric_product_completed',{})
    poles = [Complex(1), Complex(7, 24) / 25, Complex(-20, 15) / 25,
             Complex(-20, -15) / 25, Complex(7, -24) / 25]
    selected = None
    pole_trials = []
    if progress is not None:progress('safe_cayley_invariants_started',{})
    pole_invariants=special_unitary_four_invariants(s,verify_identities=False)
    if known_real_spin_trace:
        if verify_identities and pole_invariants['trace'].imag!=0:
            raise ArithmeticError('Declared real spin trace has a nonzero imaginary part')
        pole_invariants['trace']=Complex(pole_invariants['trace'].real,0)
        pole_invariants['trace_reality_identity']='RIGHT source erow dot q = 0; local spin-trace invariance'
    if progress is not None:progress('safe_cayley_invariants_completed',{})
    for pole_index, pole in enumerate(poles):
        if progress is not None:
            progress('safe_cayley_pole_started',{'pole_index':pole_index})
        pole_values=cayley_inverse_norm_numerator(pole_invariants,pole)
        determinant_real=pole_values['determinant_real']
        adjugate_norm_squared=pole_values['adjugate_frobenius_squared']
        determinant_squared=pole_values['determinant_squared']
        denominator=adjugate=None
        if verify_identities:
            denominator=eye(4)+pole*s
            dense_adjugate,dense_determinant=_adjugate4_and_determinant(
                denominator,known_symmetric=True)
            if (dense_determinant!=pole*pole*determinant_real
                    or frob_squared(dense_adjugate)!=adjugate_norm_squared):
                raise ArithmeticError('Scalar-invariant safe-pole identity differs from dense adjugate')
        determinant_sign,determinant_predicate=certified_real_sign(determinant_real,with_evidence=True)
        if determinant_sign == 0:
            pole_trials.append({'index': pole_index, 'nonsingular': False,
                                'determinant_predicate':determinant_predicate,
                                'norm_evaluation':pole_values['method']})
            continue
        margin_sign,margin_predicate=certified_real_sign(
            25*determinant_squared-adjugate_norm_squared,with_evidence=True)
        accepted=margin_sign>=0
        pole_trials.append({'index': pole_index, 'nonsingular': True,
                            'adjugate_frobenius_squared':adjugate_norm_squared,
                            'determinant_absolute_squared':determinant_squared,
                            'determinant_predicate':determinant_predicate,
                            'norm_margin_predicate':margin_predicate,
                            'norm_evaluation':pole_values['method'],
                            'comparison':'adjugate_squared <= 25 determinant_squared',
                            'accepted': accepted})
        if accepted:
            if progress is not None:progress('selected_cayley_adjugate_started',{'pole_index':pole_index})
            adjugate=special_unitary_cayley_adjugate(s,pole,pole_invariants)
            if verify_identities and frob_squared(adjugate-dense_adjugate)!=0:
                raise ArithmeticError('Cayley-Hamilton adjugate differs from literal minors')
            inverse_determinant_real=1/determinant_real
            inverse=adjugate*(conj(pole*pole)*inverse_determinant_real)
            inverse_norm_squared=adjugate_norm_squared*inverse_determinant_real*inverse_determinant_real
            pole_trials[-1]['inverse_frobenius_squared']=inverse_norm_squared
            if verify_identities and frob_squared(denominator*inverse-eye(4))!=0:
                raise ArithmeticError('Explicit safe-pole adjugate inverse failed')
            if progress is not None:progress('selected_cayley_adjugate_completed',{'pole_index':pole_index})
            selected = (pole_index, pole, inverse)
            break
    if selected is None:
        raise ArithmeticError("no prescribed safe Cayley pole for an exact unitary")
    pole_index, pole, inverse = selected
    if progress is not None:
        progress('safe_cayley_pole_selected',{'pole_index':pole_index})
    ac = I * (2 * inverse - eye(4)) / 16
    if not verify_identities:
        ac = matrix_from_function(4, 4, lambda i, j:
             real_from_identity(ac[i, j], identity='equation 14.14 is real symmetric'))
    # The exact coefficient/eigenvalue embeddings are joined before RREF.
    # This evaluates the literal source Ac-tI with its original first-pivot
    # and canonical free-column rules, without cross-field expression swell.
    spectral_evaluation={}
    native_columns=[]
    source_kernel_pencil=None
    if known_real_spin_trace:
        # C-tL=16d(Ac-tI), with d!=0 already proved at the selected pole.
        # A common nonzero scalar of either sign leaves the unique RREF and
        # its source free-column/positive-normalization conventions unchanged.
        # C=-2 Im(conj(z²) adj(I+zS)) avoids constructing canceled imaginary
        # coordinates and avoids individual divisions before field import.
        numerator=matrix_from_function(4,4,lambda i,j:
            -2*imag(conj(pole*pole)*adjugate[i,j]))
        common_scalar=16*determinant_real
        source_kernel_pencil={'matrix':numerator,'linear':common_scalar*eye(4),
                              'common_scalar':common_scalar}
    values, o, multiplicities,raw_columns = real_symmetric_eigh(ac, return_multiplicities=True,
                                                 verify_identities=verify_identities,
                                                 progress=progress,
                                                 joint_field=True,return_raw_columns=True,
                                                 prescribed_polynomial=special_unitary_cayley_polynomial(
                                                     pole_invariants,pole,determinant_real),
                                                 explicit_radical_roots=bool(known_real_spin_trace and pole==1),
                                                 evaluation_record=spectral_evaluation,
                                                 joint_kernel_pencil=source_kernel_pencil,
                                                 native_column_data=native_columns)
    if progress is not None:
        progress('spectral_orientation_started',{})
    orientation,orientation_witness = _orthogonal_orientation(o,verify_identity=verify_identities)
    if progress is not None:
        progress('spectral_orientation_completed',{'orientation':orientation})
    if orientation == -1:
        o = matrix_from_function(4, 4, lambda i, j: -o[i, j] if j == 3 else o[i, j])
        raw_columns=matrix_from_function(4,4,lambda i,j:
                                        -raw_columns[i,j] if j==3 else raw_columns[i,j])
        if native_columns[-1] is not None:
            record=native_columns[-1]
            record['native_numerator']=[(-a,-b) for a,b in record['native_numerator']]
            record['source_orientation_sign']=-1
    elif orientation != 1:
        raise ArithmeticError("orthogonal eigenbasis determinant is not a sign")
    diagonal_circle_indices=None
    if spectral_evaluation.get('method')=='exact_diagonal_original_standard_kernels':
        diagonal_circle_indices=[j for group in spectral_evaluation['source_free_column_groups']
                                 for j in group]
        lam=[Complex(s[j,j]) for j in diagonal_circle_indices]
        if verify_identities:
            if any(s[i,j]!=0 for i in range(4) for j in range(4) if i!=j):
                raise ArithmeticError('Diagonal Cayley inverse did not give diagonal S')
            literal=[conj(pole)*(1+16*I*t)/(1-16*I*t) for t in values]
            if lam!=literal:
                raise ArithmeticError('Diagonal source eigen-circles differ from the Cayley inverse')
    else:
        lam = [conj(pole) * (1 + 16 * I * t) / (1 - 16 * I * t) for t in values]
    if progress is not None:progress('spectral_principal_roots_started',{})
    w = [circle_sqrt(z) for z in lam]
    if progress is not None:progress('spectral_principal_roots_completed',{})
    product_factors=_spectral_root_product_factors(lam,w,multiplicities,
                                                   verify_identities=verify_identities)
    product_sign,product_sign_evidence=certified_unit_product_sign(product_factors,
        sign_identity='The source spectral circles are the eigenvalues of S=Uc.T*Uc in SU(4); each retained principal root squares to its circle, so the four-root product squares to det(S)=1. Whole-eigenspace pairing uses these same exact squares.',
        verify_identity=verify_identities,with_evidence=True)
    linked_product_evidence={
        'method':'pair_identical_principal_roots_then_certify_known_sign_of_separate_factors',
        'source_multiplicities':list(multiplicities),
        'paired_root_count':sum(2*(m//2) for m in multiplicities),
        'all_source_roots_retained_in_source_order':True,
        'paired_root_identities_checked':bool(verify_identities),
        'literal_four_root_product_evaluated':False,
        'sign_proof':product_sign_evidence}
    linked_last_flip = product_sign == -1
    if linked_last_flip:
        w[3] = -w[3]
    if progress is not None:
        progress('spectral_linked_root_sign_completed',{'decision':product_sign})
    if progress is not None:
        progress('spectral_left_orthogonal_factor_started',{})
    action=uc
    if left_action is not None:
        action=as_matrix(left_action)
        if verify_identities:
            positive_scale=Real(1)
            for factor in left_action_scale_factors:
                factor=Real(factor)
                if factor<=0:raise ValueError('KAK left-action scale is not positive')
                positive_scale*=factor
            if frob_squared(action-positive_scale*original)!=0:
                raise ValueError('KAK left action is not the declared positive multiple')
    column_progress=(None if progress is None else
                     lambda event,data:progress('left_orthogonal_'+event,data))
    coordinate_columns=None
    if left_action_native is not None:
        coordinate_columns=native_positive_left_columns(left_action_native,raw_columns,w,
            unit_phase=conj(scalar),original_unit_action=uc,
            verify_identity=verify_identities,progress=column_progress,
            native_column_data=native_columns)
    elif left_action_unphased is not None:
        coordinate_columns=coordinate_positive_left_columns(
            _magic_basis_transform(as_matrix(left_action_unphased)),raw_columns,w,
            unit_phase=Complex(left_action_unit_phase)*conj(scalar),
            positive_scale_square=left_action_scale_square,
            source_factorization_identity='The retained unit phase times the unphased action equals the original positive action, which equals s times the original unitary input for s>0. The original linked spectral columns satisfy Uc*O_j=w_j*OL_j.',
            original_unit_action=uc,verify_identity=verify_identities,
            progress=column_progress)
    elif left_action is None:
        coordinate_columns=coordinate_unit_left_columns(action,raw_columns,w,
            unit_action_identity='The action is the unchanged unitary magic-basis matrix Uc. The original signed standard spectral columns satisfy Uc*O_j=w_j*OL_j with real unit OL_j.',
            verify_identity=verify_identities,progress=column_progress)
    if coordinate_columns is None:
        if left_action is not None:
            action=_magic_basis_transform(action*conj(scalar))
        ol,ol_evidence = _real_left_columns(action,raw_columns,w,
                                           progress=column_progress)
    else:
        ol,ol_evidence=coordinate_columns
    if verify_identities and frob_squared(ol-uc*o*_diag([conj(z) for z in w]))!=0:
        raise ArithmeticError('Real-column KAK recovery changed the literal linked left factor')
    if progress is not None:
        progress('spectral_left_orthogonal_factor_completed',{})
    if verify_identities and (ol.det() != 1 or any(imag(ol[i, j]) != 0 for i in range(4) for j in range(4))):
        raise ArithmeticError("linked roots did not produce a real special orthogonal left factor")
    if progress is not None:
        progress('spectral_signed_local_lifts_started',{})
    from .exact_scalar import _CA
    local_lift_evidence={}
    if _CA is not None:
        lift_premises=(
            'The source linked spectral roots and orientation-corrected complete real eigenspaces give the real special orthogonal factor OL = Uc O diag(conj(w)).',
            'The source complete standard real eigenspaces are orthonormal, and the original determinant sign correction makes O special orthogonal; O.T remains special orthogonal.')
        factors=[]
        for label,orthogonal,premise in zip(('left','right'),(ol,o.T),lift_premises):
            def lift_progress(event,data,label=label):
                if progress is not None:progress('signed_'+label+'_'+event,data)
            pair,proof=source_local_lift_retained(orthogonal,
                source_lift_identity=premise,verify_identity=verify_identities,
                progress=lift_progress,with_evidence=True,
                defer_coordinates=(left_action_native is not None))
            factors.append(pair);local_lift_evidence[label]=proof
        (l1,l2),(r1,r2)=factors
    else:
        l1, l2 = local_lift(_magic_basis_transform(ol, inverse=True), verify_identities=verify_identities)
        r1, r2 = local_lift(_magic_basis_transform(o.T, inverse=True), verify_identities=verify_identities)
        local_lift_evidence={'method':'literal_dense_magic_basis_and_Pauli_trace_source_lift',
                             'literal_signed_factor_identity_checked':bool(verify_identities)}
    if progress is not None:
        progress('spectral_signed_local_lifts_completed',{})
    if progress is not None:progress('cartan_principal_circles_started',{})
    (za,zb,zc),cartan_circle_evidence=_cartan_circles_from_spectral_roots(
        lam,w,multiplicities,product_sign,verify_identities=verify_identities)
    if progress is not None:progress('cartan_principal_circles_completed',{})
    ratio_sign,cartan_sign_evidence=certified_unit_product_sign(
        [za,conj(zb),zc,conj(w[0])],
        sign_identity='The source circle squares are za^2=w0*w2, zb^2=w1*w2, zc^2=w0*w1. Unit-circle conjugation is inversion, so (za*conj(zb)*zc*conj(w0))^2=1 exactly.',
        verify_identity=verify_identities,with_evidence=True)
    cartan_sign_flip = ratio_sign == -1
    if cartan_sign_flip:
        za = -za
    if progress is not None:progress('cartan_linked_sign_completed',{'decision':ratio_sign})
    reconstructed = None
    if verify_identities:
        cartan = rotation(kron(X, X), za) * rotation(kron(Y, Y), zb) * rotation(kron(Z, Z), zc)
        reconstructed = scalar * kron(l1, l2) * cartan * kron(r1, r2)
        if frob_squared(reconstructed - original) != 0:
            raise ArithmeticError("signed KAK did not reconstruct the input exactly")
    return {'L1': l1, 'L2': l2, 'R1': r1, 'R2': r2,
            'circles': (za, zb, zc), 'scalar': scalar,
            'residual': Real(0) if verify_identities else None, 'reconstructed': reconstructed,
            'cayley_pole': pole, 'spectral_residual': Real(0) if verify_identities else None,
            'witness': {'source_section': '14.4', 'exact_identity_checked': bool(verify_identities),
                        'special_unitary_premise_supplied': bool(known_special_unitary),
                        'input_exactly_compacted': bool(compact_input),
                        'symmetric_product_evaluated_from_known_factors': magic_symmetric_product is not None,
                        'unscaled_magic_transform_omitted_using_supplied_invariants_and_positive_action':unscaled_magic_omitted,
                        'real_spin_trace_premise_supplied':bool(known_real_spin_trace),
                        'real_spin_trace_identity_checked':bool(known_real_spin_trace and verify_identities),
                        'safe_pole_evaluation':'identical SU4 scalar norm predicate with certified enclosure separation or total exact fallback',
                        'cayley_characteristic_polynomial_evaluation':'identical monic polynomial from SU4 scalar invariants',
                        'cayley_scalar_polynomial_dense_identity_checked':bool(verify_identities),
                        'source_even_quartic_radical_evaluation':bool(known_real_spin_trace and pole==1),
                        'kernel_evaluation':'original shifted-matrix canonical kernels; exact diagonal standard columns or verified selected field',
                        'spectral_evaluation':spectral_evaluation,
                        'eigenvalue_circle_evaluation':{
                            'method':('same_S_diagonal_entries_in_source_kernel_order' if diagonal_circle_indices is not None
                                      else 'literal_inverse_Cayley_map'),
                            'diagonal_indices':diagonal_circle_indices,
                            'dense_inverse_Cayley_identity_checked':bool(
                                diagonal_circle_indices is not None and verify_identities)},
                        'orientation_sign_proof':orientation_witness,
                        'left_orthogonal_product_evaluation':ol_evidence,
                        'signed_local_lift_evaluation':local_lift_evidence,
                        'left_action_known_positive_multiple':left_action is not None or left_action_native is not None,
                        'left_action_positive_scale_premise_supplied':left_action is not None or left_action_native is not None,
                        'left_action_scale_identity_checked':bool(verify_identities and (left_action is not None or left_action_native is not None)),
                        'left_action_positive_scale_factor_count':(
                            len(left_action_native.get('positive_scale_specs',()))
                            if left_action_native is not None else len(left_action_scale_factors)),
                        'left_action_unphased_factorization_supplied':left_action_unphased is not None,
                        'left_action_native_selected_tower_supplied':left_action_native is not None,
                        'pole_index': pole_index, 'pole_trials': pole_trials,
                        'eigenspace_multiplicities': multiplicities,
                        'eigenvalues': values, 'spectral_circles': w,
                        'linked_spectral_root_product_evaluation':linked_product_evidence,
                        'cartan_linked_sign_proof':cartan_sign_evidence,
                        'cartan_principal_circle_evaluation':cartan_circle_evidence,
                        'last_spectral_root_flipped': linked_last_flip,
                        'cartan_first_circle_flipped': cartan_sign_flip},
            'arithmetic_status': 'exact algebraic arithmetic in selected embedding'}


def signed_kak_left_factored(first, second, core, verify_identities=True, kak=None,
                             magic_symmetric_product=None, progress=None,
                             left_action=None,left_action_scale_factors=(),
                             known_real_spin_trace=False,left_action_unphased=None,
                             left_action_unit_phase=None,left_action_scale_square=None,
                             left_action_native=None):
    """Evaluate §14.4 on ``(first tensor second) core`` without dense mixing.

    The supplied first/second factors belong to SU(2). In the magic basis the
    left tensor is real orthogonal, hence Uc.T*Uc is *identical* to that of core.
    The safe pole, ordered whole kernels, and linked roots are consequently
    unchanged. Reattaching the local tensor and fixing both quaternion signs
    reproduces the prescribed first-longest-row lift, not a new KAK gauge.
    No circle or scalar phase is modified by this evaluation identity.
    """
    first, second, core = as_matrix(first), as_matrix(second), as_matrix(core)
    if verify_identities:
        for local in (first, second):
            if local.shape != (2, 2) or frob_squared(local.H * local - I2) != 0 or local.det() != 1:
                raise ValueError('left-factored KAK requires two exact SU(2) factors')
    result = (signed_kak(core, verify_identities=verify_identities,
                         known_special_unitary=True, compact_input=False,
                         magic_symmetric_product=magic_symmetric_product,progress=progress,
                         left_action=left_action,left_action_scale_factors=left_action_scale_factors,
                         left_action_unphased=left_action_unphased,
                         left_action_unit_phase=left_action_unit_phase,
                         left_action_scale_square=left_action_scale_square,
                         left_action_native=left_action_native,
                         known_real_spin_trace=known_real_spin_trace)
              if kak is None else kak(core))
    if result.get('scalar', Complex(1)) != 1:
        raise ArithmeticError('declared special-unitary core returned a scalar phase')
    left1, left2 = first * result['L1'], second * result['L2']
    quaternion = _entries(matrix_quat(left1, known_quaternion=True))
    pivot = _first_largest([x * x for x in quaternion])
    simultaneous_sign_flip = quaternion[pivot] < 0
    if simultaneous_sign_flip:
        left1, left2 = -left1, -left2
    out = dict(result)
    out['L1'], out['L2'] = left1, left2
    out['witness'] = dict(result.get('witness', {}),
        left_local_tensor_factored_before_spectral_step=True,
        invariant='Uc.T Uc unchanged under known left SU(2) tensor SU(2)',
        reattached_local_lift_pivot=pivot,
        reattached_local_lift_both_signs_flipped=simultaneous_sign_flip)
    out['reconstructed'] = None
    if verify_identities:
        za, zb, zc = out['circles']
        cartan = rotation(kron(X, X), za) * rotation(kron(Y, Y), zb) * rotation(kron(Z, Z), zc)
        reconstructed = kron(left1, left2) * cartan * kron(out['R1'], out['R2'])
        if frob_squared(reconstructed - kron(first, second) * core) != 0:
            raise ArithmeticError('left-factored signed KAK does not reconstruct exactly')
        out['reconstructed'] = reconstructed
    return out


q_matrix = quat_matrix
q_components = matrix_quat
su2_to_quaternion = matrix_quat
quaternion_to_su2 = quat_matrix
z_rotation = lambda z: rotation(Z, z)
