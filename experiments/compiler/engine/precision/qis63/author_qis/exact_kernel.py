"""Canonical exact kernels in one selected common number field.

This is a representation change for the manuscript Section 14.1 kernel rule.
Every original real/imaginary coordinate and the selected eigenvalue is
embedded into one proved real number field before elimination.  Complex
arithmetic is performed as pairs over that field.  Pivots and free columns use
exactly the order of ``Matrix.rref``; no eigenvector, rank, or root is selected
by a tolerance.  An optional pencil is evaluated *after* the embedding, so
the relation between its coefficients and the selected root is retained.
"""
from __future__ import annotations

from fractions import Fraction

from . import exact_scalar as s
from .exact_matrix import Matrix, as_matrix
from .exact_numberfield import (
    b, _q, _fraction, _signature, SelectedNumberField,
    quadratic_coefficient_field,
)
from .exact_field_extension import common_coefficient_field


def _zero(value):
    return value[0].is_zero() and value[1].is_zero()


def _add(left, right):
    return left[0] + right[0], left[1] + right[1]


def _neg(value):
    return -value[0], -value[1]


def _sub(left, right):
    return left[0] - right[0], left[1] - right[1]


def _mul(left, right):
    a, c = left
    d, e = right
    if c.is_zero():
        return a * d, a * e
    if e.is_zero():
        return a * d, c * d
    return a * d - c * e, a * e + c * d


def _div(left, right):
    a, c = left
    d, e = right
    if e.is_zero():
        if d.is_zero():
            raise ZeroDivisionError("An exact kernel pivot is zero")
        return a / d, c / d
    denominator = d * d + e * e
    if denominator.is_zero():
        raise ArithmeticError("A nonzero pair in a real field had zero squared modulus")
    return (a * d + c * e) / denominator, (c * d - a * e) / denominator


def _conj(value):
    return value[0],-value[1]


def _inner(left,right,zero):
    result=zero
    for a,c in zip(left,right):
        result=_add(result,_mul(_conj(a),c))
    return result


class JointFieldMatrix:
    """A matrix or pencil with a verified selected embedding for all inputs.

    ``shift`` is a selected exact real eigenvalue.  With ``linear=None`` the
    represented matrix is ``matrix-shift*I``; otherwise it is
    ``matrix-shift*linear``.  With no shift it is simply ``matrix``.
    Original coordinates are canonicalized before forming the shift/pencil.
    """

    def __init__(self, matrix, *, shift=None, linear=None, progress=None):
        self.matrix = as_matrix(matrix)
        self.rows, self.cols = self.matrix.shape
        if self.rows > 4 or self.cols > 4:
            raise ValueError("The manuscript exact kernel backend has order at most four")
        self.linear = as_matrix(linear) if linear is not None else None
        if self.linear is not None and self.linear.shape != self.matrix.shape:
            raise ValueError("The two exact pencil matrices must have the same shape")
        if self.linear is not None and shift is None:
            raise ValueError("A linear pencil requires its selected parameter")
        if shift is not None and self.linear is None and self.rows != self.cols:
            raise ValueError("An identity shift requires a square matrix")
        self.shift = None if shift is None else s.Real(shift)
        self.progress = progress
        self._event("joint_kernel_input_conversion_started", rows=self.rows, cols=self.cols)

        raw_values = []
        indices = {}
        object_values = {}

        def raw_index(value):
            # This local object cache retains references, so id reuse cannot
            # occur. Mathematical de-duplication uses complete selected-root
            # records, not a digest or a numerical approximation.
            key = id(value)
            if key in object_values:
                return object_values[key][1]
            raw = s._qq(value._v)
            signature = _signature([raw])
            if signature not in indices:
                indices[signature] = len(raw_values)
                raw_values.append(raw)
                self._event("joint_kernel_coordinate_canonicalized",
                            coordinate_index=len(raw_values)-1,
                            degree=len(signature[0][0])-1)
            result = indices[signature]
            object_values[key] = (value, result)
            return result

        def matrix_indices(matrix):
            return [[(raw_index(matrix[i,j].real), raw_index(matrix[i,j].imag))
                     for j in range(matrix.cols)] for i in range(matrix.rows)]

        original_indices = matrix_indices(self.matrix)
        linear_indices = matrix_indices(self.linear) if self.linear is not None else None
        shift_index = raw_index(self.shift) if self.shift is not None else None
        self._event("joint_kernel_input_conversion_completed", distinct_coordinates=len(raw_values))

        # The quadratic shortcut is an exact discriminant identity. All other
        # irrational cases use the finite primitive-element construction with
        # independently checked selected embeddings.
        common = quadratic_coefficient_field(raw_values)
        if common is None:
            common = common_coefficient_field(raw_values)
        self.field = None
        if common is None:
            self.domain = b.QQ
            elements = [self.domain(value) for value in raw_values]
            self.generator = None
            field_evidence = dict(method="exact_rational_field",
                                  all_embeddings_verified_exactly=True)
            degree = 1
        else:
            theta, representations, field_evidence = common
            self.field = SelectedNumberField(theta)
            self.domain = self.field.K
            elements = [self.field.element(rep) for rep in representations]
            self.generator = s.Real._from_raw(theta, checked=True)
            degree = self.field.degree
        self.evidence = dict(
            method="joint_selected_number_field_canonical_rref",
            field_degree=degree,
            distinct_input_real_coordinates=len(raw_values),
            field_construction=field_evidence,
            original_matrix_rows=self.rows,
            original_matrix_cols=self.cols,
            pencil_evaluated_after_embedding=shift is not None,
            same_first_nonzero_pivot_order=True,
            numerical_rank_decisions=False,
            approximate_values_used=False,
        )
        self._event("joint_kernel_field_completed", field_degree=degree)
        self.zero = (self.domain(0), self.domain(0))
        self.one = (self.domain(1), self.domain(0))

        def embedded(entries):
            return [[(elements[real], elements[imag]) for real,imag in row]
                    for row in entries]

        self.entries = embedded(original_indices)
        if shift_index is not None:
            parameter = (elements[shift_index], self.domain(0))
            linear_entries = (embedded(linear_indices) if linear_indices is not None
                              else [[self.one if i==j else self.zero
                                     for j in range(self.cols)] for i in range(self.rows)])
            self.entries = [[_sub(self.entries[i][j], _mul(parameter,linear_entries[i][j]))
                             for j in range(self.cols)] for i in range(self.rows)]
        self._event("joint_kernel_pencil_evaluated")

    def _event(self, name, **data):
        if self.progress is not None:
            self.progress(name, data)

    def scalar(self, value):
        def coordinate(element):
            coefficients = (self.field.coefficients(element) if self.field is not None
                            else (_fraction(element),))
            if not coefficients:
                return s.Real(0)
            if len(coefficients)==1:
                return s.Real(coefficients[0])
            result=s.Real(0)
            for coefficient in reversed(coefficients):
                result=result*self.generator+coefficient
            return result
        if value[1].is_zero():
            return coordinate(value[0])
        return s.Complex(coordinate(value[0]),coordinate(value[1]))

    def rref_native(self):
        entries=[row[:] for row in self.entries]
        pivot_row=0
        pivots=[]
        for column in range(self.cols):
            selected=next((row for row in range(pivot_row,self.rows)
                           if not _zero(entries[row][column])),None)
            if selected is None:
                continue
            if selected!=pivot_row:
                entries[selected],entries[pivot_row]=entries[pivot_row],entries[selected]
            pivot=entries[pivot_row][column]
            for j in range(column,self.cols):
                entries[pivot_row][j]=_div(entries[pivot_row][j],pivot)
            for row in range(self.rows):
                if row==pivot_row:
                    continue
                factor=entries[row][column]
                if _zero(factor):
                    continue
                for j in range(column,self.cols):
                    entries[row][j]=_sub(entries[row][j],_mul(factor,entries[pivot_row][j]))
            pivots.append(column)
            self._event("joint_kernel_pivot_completed",row=pivot_row,column=column)
            pivot_row+=1
            if pivot_row==self.rows:
                break
        self.evidence.update(pivots=list(pivots),rank=len(pivots))
        return entries,tuple(pivots)

    def rref(self):
        entries,pivots=self.rref_native()
        return Matrix([[self.scalar(value) for value in row] for row in entries],
                      cols=self.cols),pivots

    def nullspace(self):
        vectors=self.nullspace_native()
        result=[Matrix([self.scalar(value) for value in native]) for native in vectors]
        self._event("joint_kernel_completed",dimension=len(result))
        return result

    def nullspace_native(self):
        reduced,pivots=self.rref_native()
        free=[column for column in range(self.cols) if column not in pivots]
        vectors=[]
        for column in free:
            native=[self.zero for _ in range(self.cols)]
            native[column]=self.one
            for row,pivot in enumerate(pivots):
                native[pivot]=_neg(reduced[row][column])
            # This exact verification takes place in the same field and proves
            # the represented original kernel identity, without re-expanding
            # the values in a separate algebraic-expression engine.
            for row in self.entries:
                total=self.zero
                for a,bvalue in zip(row,native):
                    total=_add(total,_mul(a,bvalue))
                if not _zero(total):
                    raise ArithmeticError("The joint-field canonical kernel identity failed")
            vectors.append(native)
        self.evidence.update(free_columns=free,kernel_dimension=len(vectors),
                             kernel_identity_verified_in_selected_field=True)
        return vectors

    def orthonormal_nullspace(self):
        """The identical canonical Gram--Schmidt basis, computed in one field.

        Projection uses unnormalized orthogonal vectors and exact squared
        norms. This is algebraically the same projector as a normalized
        vector, so square roots are only introduced after all projections.
        First-nonzero phases match ``exact_matrix.orthonormalize`` exactly.
        """
        vectors=self.nullspace_native()
        self._event("joint_kernel_orthogonalization_started",dimension=len(vectors))
        orthogonal=[]
        norms=[]
        for original in vectors:
            vector=list(original)
            for previous,norm in zip(orthogonal,norms):
                factor=_div(_inner(previous,vector,self.zero),(norm,self.domain(0)))
                vector=[_sub(value,_mul(old,factor)) for value,old in zip(vector,previous)]
            norm=_inner(vector,vector,self.zero)
            if not norm[1].is_zero():
                raise ArithmeticError("An exact native squared norm is not real")
            if norm[0].is_zero():
                continue
            # The selected coefficient field is real. Hence a nonzero sum
            # of coordinate absolute squares is strictly positive in this
            # embedding; no cancellation-sensitive sign rediscovery is needed.
            self._event("joint_kernel_squared_norm_positive_by_identity",basis_index=len(orthogonal))
            orthogonal.append(vector)
            norms.append(norm[0])
        if len(orthogonal)!=len(vectors):
            raise ArithmeticError("A canonical exact kernel lost an independent vector")

        adjusted=[]
        adjusted_norms=[]
        positive_roots=[]
        basis_coordinate_choices=[]
        for index,(vector,norm) in enumerate(zip(orthogonal,norms)):
            first=next(value for value in vector if not _zero(value))
            if first[1].is_zero():
                self._event("joint_kernel_first_coordinate_sign_started",basis_index=index)
                direction=(self.field.sign(first[0]) if self.field is not None
                           else int(first[0]>0)-int(first[0]<0))
                if direction<0:
                    vector=[_neg(value) for value in vector]
                self._event("joint_kernel_first_coordinate_sign_completed",basis_index=index)
            else:
                # v * conjugate(z)/sqrt(||v||² |z|²) is exactly the
                # first-coordinate phase of v/sqrt(||v||²).
                norm=norm*(first[0]*first[0]+first[1]*first[1])
                vector=[_mul(value,_conj(first)) for value in vector]
            # The later real-symmetric source convention chooses the first
            # largest squared coordinate and makes it positive. A common
            # positive normalization cannot change either this index or sign.
            magnitudes=[a*a+c*c for a,c in vector]
            largest=0
            for coordinate_index in range(1,len(vector)):
                difference=magnitudes[coordinate_index]-magnitudes[largest]
                direction=(self.field.sign(difference) if self.field is not None
                           else int(difference>0)-int(difference<0))
                if direction>0:largest=coordinate_index
            real_coordinates=all(c.is_zero() for _,c in vector)
            largest_sign=None
            if real_coordinates:
                coordinate=vector[largest][0]
                largest_sign=(self.field.sign(coordinate) if self.field is not None
                              else int(coordinate>0)-int(coordinate<0))
            basis_coordinate_choices.append(dict(
                first_largest_squared_coordinate_index=largest,
                largest_coordinate_real_sign=largest_sign,
                basis_coordinates_real=real_coordinates,
                choices_proved_before_common_positive_normalization=True))
            self._event("joint_kernel_norm_canonicalization_started",basis_index=index)
            raw_norm=(self.field.selected_raw(norm) if self.field is not None
                      else b.QQbar(norm))
            self._event("joint_kernel_norm_canonicalized",basis_index=index)
            positive_roots.append(raw_norm.sqrt())
            adjusted.append(vector)
            adjusted_norms.append(norm)
            self._event("joint_kernel_positive_norm_root_selected",basis_index=index)
        # Keep each final positive normalization as an explicit selected root.
        # Proving the identities in the original field before these nonzero
        # divisions avoids an unnecessary primitive-element recombination of
        # all norm roots. This is the same exact algebraic value, not an
        # independently estimated or rounded normalization.
        for i,left in enumerate(adjusted):
            for j,right in enumerate(adjusted):
                expected=(adjusted_norms[i],self.domain(0)) if i==j else self.zero
                if not _zero(_sub(_inner(left,right,self.zero),expected)):
                    raise ArithmeticError("Joint-field exact orthogonal norm identity failed")
        for vector in adjusted:
            for row in self.entries:
                residual=self.zero
                for a,value in zip(row,vector):
                    residual=_add(residual,_mul(a,value))
                if not _zero(residual):
                    raise ArithmeticError("Joint-field normalized kernel identity failed")
        result=[];numerators=[];positive_norms=[]
        for index,(vector,denominator) in enumerate(zip(adjusted,positive_roots)):
            divisor=s.Real._from_raw(denominator,checked=True)
            numerator=Matrix([self.scalar(value) for value in vector])
            numerators.append(numerator);positive_norms.append(divisor)
            result.append(numerator/divisor)
            self._event("joint_kernel_normalized_vector_exported",basis_index=index)
        self.normalization_components=dict(numerators=numerators,positive_norms=positive_norms,
            native_numerators=adjusted,native_norm_squares=adjusted_norms,native_context=self,
            relation='basis[j] = numerators[j] / positive_norms[j]',
            first_nonzero_phase_already_applied=True,
            later_source_largest_coordinate_sign_not_yet_applied=True)
        self.evidence.update(normalization_method="exact_native_unnormalized_Gram_Schmidt_then_positive_roots",
            normalization_representation="one numerator field and exact canonical positive norm roots",
            normalized_identities_proved_before_positive_root_divisions=True,
            same_first_nonzero_phase=True,
            basis_coordinate_choices=basis_coordinate_choices,
            normalized_kernel_identity_verified_in_selected_field=True,
            orthonormality_verified_in_selected_field=True)
        self._event("joint_kernel_orthonormal_completed",dimension=len(result))
        return result


def joint_field_nullspace(matrix, *, shift=None, linear=None, progress=None,
                          with_evidence=False):
    """Return the same canonical free-column kernel in a joint exact field."""
    context=JointFieldMatrix(matrix,shift=shift,linear=linear,progress=progress)
    result=context.nullspace()
    return (result,context.evidence) if with_evidence else result


def joint_field_rref(matrix, *, shift=None, linear=None, progress=None,
                     with_evidence=False):
    """Return exact RREF and pivots, preserving ``Matrix.rref`` conventions."""
    context=JointFieldMatrix(matrix,shift=shift,linear=linear,progress=progress)
    reduced,pivots=context.rref()
    return (reduced,pivots,context.evidence) if with_evidence else (reduced,pivots)


def joint_field_orthonormal_nullspace(matrix, *, shift=None, linear=None,progress=None,
                                      with_evidence=False,with_components=False):
    """Canonical complete exact kernel including its source positive normalization.

    ``with_components`` additionally returns internal exact unnormalized
    numerator columns and their positive divisors. With evidence enabled the
    return is ``(basis,evidence,components)``, otherwise ``(basis,components)``.
    Native field objects in components are internal arithmetic state, not a
    JSON certificate. A caller's later source sign flip must affect both the
    normalized column and its numerator.
    """
    context=JointFieldMatrix(matrix,shift=shift,linear=linear,progress=progress)
    result=context.orthonormal_nullspace()
    if with_components:
        return ((result,context.evidence,context.normalization_components) if with_evidence
                else (result,context.normalization_components))
    return (result,context.evidence) if with_evidence else result
