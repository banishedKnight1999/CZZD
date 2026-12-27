"""The source spectral primitive on an exactly diagonal real matrix.

For a diagonal shift A-lambda I the canonical RREF pivots are precisely the
coordinates whose diagonal differs from lambda. The free columns, in their
original increasing order, are the corresponding standard unit vectors.
They already satisfy the prescribed positive normalization and first-largest
coordinate convention. Thus this is the identical full-kernel construction,
with no characteristic-root or normalization field to create.
"""
from functools import cmp_to_key

from .exact_interval import certified_real_sign
from .exact_matrix import Matrix
from .exact_scalar import Real


def diagonal_eigenspaces(matrix, *, verify_identities=True, progress=None):
    """Return exact standard-kernel data, or ``None`` if not real diagonal.

    The successful result contains ``spaces``, ``basis_coordinate_choices``,
    ``numerators`` and a JSON-safe ``evidence`` record. Distinct eigenvalues
    are increasing, equal diagonal entries form one whole eigenspace, and
    its columns retain their original index order. All structural and order
    decisions are exact. A caller-supplied characteristic polynomial must
    still be validated by that caller before using this branch.
    """
    matrix = Matrix(matrix)
    if matrix.rows != matrix.cols:
        raise ValueError('The exact diagonal spectral matrix must be square')
    n = matrix.rows
    for i in range(n):
        for j in range(n):
            if i != j:
                # A separated nonzero coordinate rejects the branch without
                # asking Calcium to simplify an unrelated generic zero test.
                # An enclosure that contains zero still uses the total exact
                # predicate; no approximate structural decision is possible.
                if (certified_real_sign(matrix[i, j].real) != 0
                        or certified_real_sign(matrix[i, j].imag) != 0):
                    return None
        if certified_real_sign(matrix[i, i].imag) != 0:
            return None
    diagonal = [Real(matrix[i, i]) for i in range(n)]
    comparisons = {}
    comparison_methods = set()

    def compare(i, j):
        if i == j:
            return 0
        if (i, j) not in comparisons:
            sign, witness = certified_real_sign(diagonal[i]-diagonal[j],
                                                with_evidence=True)
            comparisons[i, j], comparisons[j, i] = sign, -sign
            comparison_methods.add(witness['method'])
        return comparisons[i, j]

    # Python's stable sort retains original index order at exact ties.
    ordered = sorted(range(n), key=cmp_to_key(compare))
    groups = []
    for index in ordered:
        if groups and compare(groups[-1][0], index) == 0:
            groups[-1].append(index)
        else:
            groups.append([index])
    spaces, choices, numerators = [], [], []
    for indices in groups:
        eigenvalue = diagonal[indices[0]]
        basis = [Matrix.column([Real(i == j) for i in range(n)]) for j in indices]
        if verify_identities:
            # These are the complete coordinate equations for A e_j=lambda e_j.
            # They check the original matrix rather than a surrogate polynomial.
            for j in indices:
                if any(not (matrix[i, j]-(eigenvalue if i == j else 0)).is_zero()
                       for i in range(n)):
                    raise ArithmeticError('Exact standard column failed the original eigenproblem')
        spaces.append((eigenvalue, basis))
        numerators.append([column.copy() for column in basis])
        choices.append([dict(first_largest_squared_coordinate_index=j,
                             largest_coordinate_real_sign=1,
                             basis_coordinates_real=True,
                             positive_common_norm_squared=1)
                        for j in indices])
    evidence = dict(method='exact_diagonal_original_standard_kernels',
        matrix_order=n, exactly_diagonal_and_real_checked=True,
        structural_predicate='directed_ball_separation_then_total_exact_zero',
        source_characteristic_roots_are_original_diagonal_entries=True,
        exact_eigenvalue_order_checked=True,
        order_predicate_methods=sorted(comparison_methods),
        whole_repeated_eigenspaces=True,
        source_free_column_groups=groups,
        eigenspace_multiplicities=[len(group) for group in groups],
        standard_basis_positive_normalization_proved=True,
        source_largest_coordinate_choices_preserved=True,
        original_eigenvector_coordinate_identities_checked=bool(verify_identities),
        supplied_characteristic_polynomial_validation='caller responsibility',
        approximate_zero_or_order_decisions=False,
        exact_source_values_or_bases_changed=False)
    if progress is not None:
        progress('spectral_diagonal_eigenspaces_completed', evidence)
    return dict(spaces=spaces, basis_coordinate_choices=choices,
                numerators=numerators, evidence=evidence)
