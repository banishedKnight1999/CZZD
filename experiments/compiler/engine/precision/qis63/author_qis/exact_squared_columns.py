"""Literal source KAK columns from an exact positive-action factorization.

This module changes only how an already selected real orthogonal factor is
evaluated.  It neither selects spectral roots nor constructs new kernels.
The scoped path applies when every retained raw spectral column is a signed
coordinate vector.  Non-coordinate kernels are returned to the caller's
original evaluation path.
"""
from .exact_scalar import Real, Complex, canonicalize, sqrt_nonnegative
from .exact_matrix import as_matrix, Matrix, eye
from .exact_interval import certified_real_sign, certified_nonzero_real_product_sign


def _coordinate_columns(raw):
    indices, orientations = [], []
    for column in range(4):
        nonzero = []
        for row in range(4):
            value = raw[row, column]
            if certified_real_sign(value.imag) != 0:
                return None
            if certified_real_sign(value.real) != 0:
                nonzero.append((row, value.real))
        if len(nonzero) != 1:
            return None
        row, value = nonzero[0]
        if certified_real_sign(value-1) == 0:
            orientation = 1
        elif certified_real_sign(value+1) == 0:
            orientation = -1
        else:
            return None
        indices.append(row)
        orientations.append(orientation)
    if len(set(indices)) != 4:
        return None
    return indices, orientations


def coordinate_positive_left_columns(
        unphased_action, raw_vectors, spectral_roots, *, unit_phase,
        positive_scale_square, source_factorization_identity,
        original_unit_action=None, verify_identity=False, progress=None,
        probe_bits=64):
    """Return the same source ``O_L`` columns, or ``None`` outside this scope.

    The named source premise is ``unit_phase * unphased_action = kappa * Uc``
    with ``kappa > 0``, ``kappa**2 = positive_scale_square``, unit ``unit_phase``,
    and the original identity ``Uc * O_j = w_j * (O_L)_j`` with real ``O_L``.
    All matrices are already in the magic basis.  The retained ``O_j`` must be
    signed standard coordinate columns, and ``w_j`` are the original linked
    spectral roots, including any source last-column sign flip.

    For ``O_j = sigma * e_k``, each source real coordinate satisfies
    ``OL_ij**2 = abs(unphased_action[i,k])**2 / positive_scale_square``.
    Its sign is that of ``sigma * unit_phase * unphased_action[i,k] * conj(w_j)``.
    The unit phase cancels only in the squared magnitude and is retained as a
    separate factor in the rigorous sign enclosure.  A zero squared magnitude
    is decided exactly.  Positive square roots and their final signed values
    are canonicalized before a later quaternion lift joins their fields.

    Production records the algebraic constructor premise explicitly.  Debug
    mode additionally requires ``original_unit_action`` and checks the unit
    phase, positive factorization, all spectral identities, and orthogonality.
    ``None`` means the raw kernel is outside the signed-coordinate scope; it
    never represents an accepted approximate result.
    """
    if (not isinstance(source_factorization_identity, str)
            or not source_factorization_identity.strip()):
        raise ValueError("A named exact positive-action factorization is required")
    action, raw = as_matrix(unphased_action), as_matrix(raw_vectors)
    roots = tuple(Complex(root) for root in spectral_roots)
    phase, scale_square = Complex(unit_phase), Real(positive_scale_square)
    if action.shape != (4, 4) or raw.shape != (4, 4) or len(roots) != 4:
        raise ValueError("Coordinate KAK recovery requires order-four inputs")
    coordinates = _coordinate_columns(raw)
    if coordinates is None:
        return None
    if certified_real_sign(scale_square) <= 0:
        raise ValueError("The retained positive-action scale square must be positive")
    if int(probe_bits) < 2:
        raise ValueError("At least two directed-ball bits are required")
    indices, orientations = coordinates
    unit_action = None
    if verify_identity:
        if original_unit_action is None:
            raise ValueError("Debug verification requires the original unit action")
        unit_action = as_matrix(original_unit_action)
        if unit_action.shape != (4, 4):
            raise ValueError("The original unit action must have order four")
        if phase.real*phase.real+phase.imag*phase.imag != 1:
            raise ArithmeticError("The declared source scalar phase is not unit")
        if unit_action.H @ unit_action != eye(4):
            raise ArithmeticError("The declared original action is not unitary")
        scale = sqrt_nonnegative(scale_square,
            identity="The retained scale square was proved positive")
        if phase*action != scale*unit_action:
            raise ArithmeticError("The declared positive-action identity failed")
        if any(root.real*root.real+root.imag*root.imag != 1 for root in roots):
            raise ArithmeticError("A declared source spectral root is not unit")
        for column, (index, orientation, root) in enumerate(
                zip(indices, orientations, roots)):
            for row in range(4):
                literal = orientation*unit_action[row, index]*root.conjugate()
                if literal.imag != 0:
                    raise ArithmeticError("A declared source spectral column is not real")

    def emit(event, **data):
        if progress is not None:
            progress(event, data)

    columns, coordinate_evidence = [], []
    for column, (index, orientation, root) in enumerate(
            zip(indices, orientations, roots)):
        values = []
        for row in range(4):
            entry = action[row, index]
            emit("unphased_squared_magnitude_started", column=column, coordinate=row)
            squared = ((entry.real*entry.real+entry.imag*entry.imag)
                       / scale_square)
            squared = canonicalize(squared).real
            emit("unphased_squared_magnitude_canonicalized", column=column, coordinate=row)
            nonzero = certified_real_sign(squared)
            if nonzero < 0:
                raise ArithmeticError("A source coordinate squared magnitude is negative")
            if nonzero == 0:
                value, sign_evidence = Real(0), None
            else:
                direction, sign_evidence = certified_nonzero_real_product_sign(
                    (Complex(orientation), phase, entry, root.conjugate()),
                    nonzero_real_identity=("For the same signed source column, "
                                           "sigma*chi*Araw_ik*conj(w_j)=kappa*OL_ij is real; "
                                           "its squared magnitude was proved positive and kappa>0"),
                    probe_bits=probe_bits, with_evidence=True)
                value = direction*sqrt_nonnegative(squared,
                    identity="The exact source coordinate squared magnitude is positive")
                value = canonicalize(value).real
            values.append(value)
            coordinate_evidence.append(dict(
                column=column, coordinate=row, squared_magnitude_zero=(nonzero == 0),
                zero_decision="exact_canonical_algebraic_value",
                directed_sign=sign_evidence, final_coordinate_canonicalized=True))
            emit("unphased_squared_source_column_value_completed",
                 column=column, coordinate=row)
        columns.append(values)
    result = Matrix([[columns[column][row] for column in range(4)] for row in range(4)])
    if verify_identity:
        if result.T @ result != eye(4):
            raise ArithmeticError("The recovered source real columns are not orthonormal")
        for column in range(4):
            for row in range(4):
                if result[row, column]*roots[column] != orientations[column]*unit_action[row, indices[column]]:
                    raise ArithmeticError("A source literal spectral column identity failed")
    evidence = dict(
        method="retained_unphased_positive_action_squared_coordinate_and_exact_linked_sign",
        source_factorization_identity=source_factorization_identity,
        source_factorization_premise_supplied=True,
        source_positive_scale_premise_supplied=True,
        positive_scale_square_checked=True,
        unit_scalar_phase_canceled_from_magnitude_only=True,
        unit_scalar_phase_retained_in_sign_product=True,
        source_coordinate_indices=indices, source_coordinate_orientations=orientations,
        signed_standard_raw_columns_checked=True,
        source_spectral_roots_and_linked_signs_preserved=True,
        coordinate_evidence=coordinate_evidence,
        final_signed_coordinates_canonicalized=True,
        source_factorization_and_full_spectral_identity_checked=bool(verify_identity),
        global_action_column_field_join_used=False,
        approximate_decisions_used=False)
    return result, evidence
