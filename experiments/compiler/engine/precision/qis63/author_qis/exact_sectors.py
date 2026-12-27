"""Homogeneous exact evaluation of the manuscript's linked sector rotations.

The selected determinant phase, equal-trace pair, and zero branch are the
original Section 9 choices.  All polynomial contractions and zero tests are
performed in one selected real field before their common positive factors
are exported.  This module does not choose a different circuit or gauge.
"""
from __future__ import annotations

from . import exact_scalar as s
from .exact_joint import JointRealField, QuadraticRadicalAlgebra
from .exact_kernel import _add, _sub, _mul, _conj, _zero
from .exact_numberfield import _q
from .exact_quadratic_tower import SelectedQuadraticTower
from .exact_matrix import as_matrix


def joint_equal_trace_sectors(raw_axis, plus, minus, *, progress=None,
                              with_evidence=False):
    """Evaluate the same linked phase and equal-trace rotation in Section 9.

    ``plus`` and ``minus`` are complex quaternion coefficients before the
    linked determinant division.  The unit-sector and linked-phase premises
    are checked exactly in the selected native field. ``raw_axis`` is any
    positive multiple of the source unit axis (including that axis itself).

    In addition to the literal quaternions, the returned conjugator vectors
    have one common positive scale removed. Their exact common squared norm
    is evaluated before radicals are exported. A downstream caller may use
    those vectors with that norm to evaluate the identical source projection.
    """
    raw_axis, plus, minus = list(raw_axis), list(plus), list(minus)
    if len(raw_axis) != 3 or len(plus) != 4 or len(minus) != 4:
        raise ValueError('Require a three-axis and two four-component sectors')
    values = {('axis', i): s.Real(x) for i, x in enumerate(raw_axis)}
    for label, row in (('plus', plus), ('minus', minus)):
        for i, value in enumerate(row):
            value = s.Complex(value)
            values[label, i, 0] = value.real
            values[label, i, 1] = value.imag
    ctx = JointRealField(values, progress=progress)
    p = [ctx.values['axis', i] for i in range(3)]
    pp = [(ctx.values['plus', i, 0], ctx.values['plus', i, 1]) for i in range(4)]
    mm = [(ctx.values['minus', i, 0], ctx.values['minus', i, 1]) for i in range(4)]
    return _equal_trace_native(ctx, p, pp, mm, with_evidence=with_evidence)


def _equal_trace_native(ctx, p, pp, mm, *, with_evidence=False):
    """Native-field core; inputs have already retained their common embedding."""
    zero, one = ctx.domain(0), ctx.domain(1)
    dot = lambda a, b: sum((x*y for x, y in zip(a, b)), zero)
    determinant = (zero, zero)
    for value in pp:
        determinant = _add(determinant, _mul(value, value))
    dr, di = determinant
    if dr*dr+di*di != one:
        raise ValueError('The source plus-sector determinant is not a unit circle')
    # qplus = plus*conj(w) and qminus = minus*w are real iff these
    # identities hold. They do not require adjoining w to check them.
    for value in pp:
        if not _zero(_sub(value, _mul(determinant, _conj(value)))):
            raise ValueError('The plus-sector linked quaternion is not real')
    for value in mm:
        if not _zero(_sub(value, _mul(_conj(determinant), _conj(value)))):
            raise ValueError('The minus-sector linked quaternion is not real')
    if dr == -one:
        phase_square, wa, wb = one, zero, one
        phase_branch = 'negative_real_determinant_positive_imaginary_root'
    else:
        phase_square = (one+dr)/2
        wa, wb = one, di/(one+dr)
        phase_branch = 'principal_root_with_positive_real_part'
    # w = c*(wa+i wb), c=sqrt(phase_square)>0. Its common positive
    # multiplier cancels from the equal-trace pair before any square root.
    qp0 = [a*wa+b*wb for a, b in pp]
    qm0 = [a*wa-b*wb for a, b in mm]
    if phase_square*dot(qp0, qp0) != one or phase_square*dot(qm0, qm0) != one:
        raise ValueError('Linked source sector quaternions do not have unit norm')
    B = dot(p, p)
    if B.is_zero():
        raise ValueError('The source equal-trace axis is zero')
    difference = [a-b for a, b in zip(qp0, qm0)]
    X, Y = dot(p, difference[1:]), difference[0]
    N = X*X+B*Y*Y
    ctx._event('equal_trace_native_invariants_completed',
               exact_pair_zero=N.is_zero(), phase_branch=phase_branch)
    # All selected roots are nonnegative. Their arguments are now reduced
    # native field elements instead of expanded products of related phases.
    phase_norm = s.Real._from_raw(ctx.raw(phase_square).sqrt(), checked=True)
    w = s.Complex(phase_norm*ctx.export(wa), phase_norm*ctx.export(wb))
    qp = [phase_norm*ctx.export(x) for x in qp0]
    qm = [phase_norm*ctx.export(x) for x in qm0]
    if N.is_zero():
        zu_squared = zu = s.Complex(1)
        v0, v1 = qp, qm
        raw_u = [ctx.export(x) for x in qp0[1:]]
        raw_v = [ctx.export(x) for x in qm0[1:]]
        if qp0[0] != qm0[0]:
            raise ArithmeticError('An exactly zero pair did not give equal traces')
        raw_norm = one/phase_square-qp0[0]*qp0[0]
        physical_norm = phase_square*raw_norm
        common_scalar = qp[0]
        branch = 'exact_zero_pair_maps_to_one'
        normalization = 'source determinant-root positive multiplier'
    else:
        # R=sqrt(N). The source pair is (X, sqrt(B)*Y)/R. Its principal
        # half-root is selected with the source -1 -> +i convention.
        raw_R = ctx.raw(N).sqrt()
        R = s.Real._from_raw(raw_R, checked=True)
        axis_norm = s.Real._from_raw(ctx.raw(B).sqrt(), checked=True)
        zu_squared = s.Complex(ctx.export(X)/R,
                               axis_norm*ctx.export(Y)/R)
        if Y.is_zero():
            direction = ctx.sign(X)
            if direction == 0:
                raise ArithmeticError('A nonzero source pair has zero coordinates')
            zu = s.Complex(1) if direction > 0 else s.Complex(0, 1)
        else:
            real_circle_raw = ctx.raw(X)/raw_R
            half_real_raw = ((1+real_circle_raw)/2).sqrt()
            half_imag_raw = ((1-real_circle_raw)/2).sqrt()
            if ctx.sign(Y) < 0:
                half_imag_raw = -half_imag_raw
            zu = s.Complex(s.Real._from_raw(half_real_raw, checked=True),
                           s.Real._from_raw(half_imag_raw, checked=True))
        # The transformed source quaternions are c/R times these raw
        # vectors. The sole extra radical is R; all contractions stay in K.
        ring = QuadraticRadicalAlgebra(ctx, {'pair_norm': N})
        r = ring.generator('pair_norm')
        const = ring.constant
        T = X*qp0[0]-Y*dot(p, qp0[1:])
        if T != X*qm0[0]-Y*dot(p, qm0[1:]):
            raise ArithmeticError('The source rotation did not equalize traces')
        raw_vectors = []
        for q in (qp0, qm0):
            reading = dot(p, q[1:])
            vector = [r*(q[j+1]-p[j]*reading/B)
                      + const(p[j]*(Y*q[0]+X*reading/B)) for j in range(3)]
            raw_vectors.append(vector)
        raw_norm = N/phase_square-T*T
        for vector in raw_vectors:
            if not ring.prove_zero(sum((x*x for x in vector), const(0))-raw_norm):
                raise ArithmeticError('Homogeneous conjugator vector norm identity failed')
        raw_u, raw_v = [[ring.export(x) for x in vector] for vector in raw_vectors]
        factor = phase_norm/R
        common_scalar = factor*ctx.export(T)
        v0 = [common_scalar]+[factor*x for x in raw_u]
        v1 = [common_scalar]+[factor*x for x in raw_v]
        physical_norm = phase_square*raw_norm/N
        branch = 'nonzero_homogeneous_source_pair'
        normalization = 'source positive determinant-root multiplier divided by pair norm'
    if ctx.sign(raw_norm) < 0:
        raise ArithmeticError('A source vector squared norm is negative')
    output = dict(w=w, zu_squared=zu_squared, zu=zu, qplus=qp, qminus=qm,
                  v0=v0, v1=v1, common_scalar=common_scalar,
                  conjugator_raw_u=raw_u, conjugator_raw_v=raw_v,
                  conjugator_raw_norm_squared=ctx.export(raw_norm),
                  common_vector_norm_squared=ctx.export(physical_norm))
    evidence = dict(ctx.evidence, method='source9_linked_sectors_homogeneous_equal_trace_pair',
                    determinant_phase_branch=phase_branch, equal_trace_branch=branch,
                    linked_phase_reality_checked_in_selected_field=True,
                    linked_sector_unit_norms_checked_in_selected_field=True,
                    pair_zero_checked_before_positive_root_division=True,
                    exact_source_negative_real_root_is_positive_imaginary=True,
                    equal_trace_identity_checked_in_selected_field=True,
                    common_vector_norm_checked_before_radical_export=True,
                    conjugator_axis_positive_scale=normalization,
                    exact_value_changed=False, approximate_values_used=False)
    ctx._event('equal_trace_sectors_completed', branch=branch)
    return (output, evidence) if with_evidence else output


def _radical_sector_field(ring, pairs, base_axis):
    """Embed only radicals used by reduced sector polynomials into one field.

    No composed sector coordinate is converted to a minimal polynomial.
    The original primitive and selected positive generators are embedded
    first, then every already-reduced polynomial is evaluated natively.
    """
    old = ring.context
    masks = set()
    for row in pairs:
        for value in row:
            for component in value:
                masks.update(i for i, coefficient in enumerate(component.coefficients)
                             if not coefficient.is_zero())
    used = [i for i in range(len(ring.names)) if any(mask & (1 << i) for mask in masks)]
    requested = {('radical', i): ring.raw_roots[i] for i in used}
    if old.field is not None:
        requested['base_primitive'] = old.field.theta
    old._event('sector_reduced_radical_embedding_started',
               used_positive_roots=[ring.names[i] for i in used],
               nonzero_monomial_masks=len(masks))
    if not requested:
        return old, [[(value[0].coefficients[0], value[1].coefficients[0]) for value in row]
                     for row in pairs], base_axis, dict(used_positive_roots=[], exact_value_changed=False)
    field = JointRealField.from_raw(requested, progress=old.progress)
    primitive = field.values.get('base_primitive')
    cache = {}
    def coefficient(value):
        if old.field is None:
            return field.domain(value)
        coefficients = old.field.coefficients(value)
        if coefficients not in cache:
            result = field.domain(0)
            for q in reversed(coefficients):
                result = result*primitive+field.domain(_q(q))
            cache[coefficients] = result
        return cache[coefficients]
    monomials = {0: field.domain(1)}
    for mask in masks:
        result = field.domain(1)
        for i in used:
            if mask & (1 << i):
                result *= field.values['radical', i]
        monomials[mask] = result
    def convert(value):
        result = field.domain(0)
        for mask, q in enumerate(value.coefficients):
            if not q.is_zero():
                result += coefficient(q)*monomials[mask]
        return result
    native = [[(convert(a), convert(b)) for a, b in row] for row in pairs]
    evidence = dict(input_field_degree=old.degree, output_field_degree=field.degree,
                    used_positive_roots=[ring.names[i] for i in used],
                    nonzero_monomial_masks=len(masks),
                    composed_sector_minimal_polynomial_import_used=False,
                    common_embedding_verified_before_sector_evaluation=True,
                    exact_value_changed=False)
    field._event('sector_reduced_radical_embedding_completed', degree=field.degree)
    return field, native, [coefficient(x) for x in base_axis], evidence


def _radical_sector_tower(ring, pairs, base_axis):
    """Keep selected roots in a tower; do not solve primitive membership."""
    tower = SelectedQuadraticTower(ring.context)
    roots = [tower.sqrt(tower(value), name=name)
             for name, value in zip(ring.names, ring.radicands)]
    monomials = {0: tower(1)}
    def convert(value):
        result = tower(0)
        for mask, coefficient in enumerate(value.coefficients):
            if coefficient.is_zero():
                continue
            if mask not in monomials:
                term = tower(1)
                for j, root in enumerate(roots):
                    if mask & (1 << j):
                        term *= root
                monomials[mask] = term
            result += tower(coefficient)*monomials[mask]
        return result
    native = [[(convert(a), convert(b)) for a, b in row] for row in pairs]
    return tower, native, [tower(x) for x in base_axis], convert


def _equal_trace_tower(t, p, pp, mm, *, export_outputs=True):
    """Complete source choices before exporting any related normalization."""
    zero, one = t(0), t(1)
    dot = lambda a, b: sum((x*y for x, y in zip(a, b)), zero)
    cmul = lambda a, b: (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    determinant = (zero, zero)
    for value in pp:
        determinant = _add(determinant, cmul(value, value))
    dr, di = determinant
    if dr*dr+di*di != one:
        raise ValueError('The constructed plus determinant is not a unit circle')
    for value in pp:
        difference = _sub(value, cmul(determinant, _conj(value)))
        if not difference[0].is_zero() or not difference[1].is_zero():
            raise ValueError('The constructed linked plus quaternion is not real')
    for value in mm:
        difference = _sub(value, cmul(_conj(determinant), _conj(value)))
        if not difference[0].is_zero() or not difference[1].is_zero():
            raise ValueError('The constructed linked minus quaternion is not real')
    if dr == -one:
        phase_square, wa, wb = one, zero, one
        phase_branch = 'negative_real_determinant_positive_imaginary_root'
    else:
        phase_square, wa, wb = (1+dr)/2, one, di/(1+dr)
        phase_branch = 'principal_root_with_positive_real_part'
    qp0 = [a*wa+b*wb for a, b in pp]
    qm0 = [a*wa-b*wb for a, b in mm]
    if phase_square*dot(qp0, qp0) != one or phase_square*dot(qm0, qm0) != one:
        raise ValueError('The selected linked sectors are not unit quaternions')
    B = dot(p, p)
    if B.is_zero():
        raise ValueError('The source axis is zero')
    X, Y = dot(p, [a-b for a, b in zip(qp0[1:], qm0[1:])]), qp0[0]-qm0[0]
    N = X*X+B*Y*Y
    pair_zero = N.is_zero()
    t._event('equal_trace_tower_pair_ready', exact_pair_zero=pair_zero,
             determinant_phase_branch=phase_branch)
    c = t.sqrt(phase_square, name='linked_sector_phase_real_multiplier')
    w = (c*wa, c*wb)
    qp, qm = [[c*x for x in q] for q in (qp0, qm0)]
    if pair_zero:
        zu2, zu = (one, zero), (one, zero)
        v0, v1 = qp, qm
        raw_u, raw_v = qp0[1:], qm0[1:]
        raw_norm = one/phase_square-qp0[0]*qp0[0]
        physical_norm = phase_square*raw_norm
        if qp0[0] != qm0[0]:
            raise ArithmeticError('An exact zero pair did not equalize source traces')
        branch = 'exact_zero_pair_maps_to_one'
        normalization = 'positive selected determinant phase multiplier'
        sine_over_axis_norm = zero
    else:
        R = t.sqrt(N, name='equal_trace_pair_norm')
        axis_norm = t.sqrt(B, name='source_equal_trace_axis_norm')
        zu2 = (X/R, axis_norm*Y/R)
        if Y.is_zero():
            zu = (one, zero) if X.sign() > 0 else (zero, one)
        else:
            half_real = t.sqrt((1+zu2[0])/2, name='source_equal_trace_principal_half_root')
            zu = (half_real, zu2[1]/(2*half_real))
        T = X*qp0[0]-Y*dot(p, qp0[1:])
        if T != X*qm0[0]-Y*dot(p, qm0[1:]):
            raise ArithmeticError('Native source equal-trace identity failed')
        vectors = []
        for q in (qp0, qm0):
            reading = dot(p, q[1:])
            vectors.append([R*(q[j+1]-p[j]*reading/B)
                            +p[j]*(Y*q[0]+X*reading/B) for j in range(3)])
        raw_u, raw_v = vectors
        raw_norm = N/phase_square-T*T
        for vector in vectors:
            if dot(vector, vector) != raw_norm:
                raise ArithmeticError('The native homogeneous vector norm is wrong')
        scale = c/R
        v0, v1 = [[scale*T]+[scale*x for x in vector] for vector in vectors]
        physical_norm = phase_square*raw_norm/N
        branch = 'nonzero_homogeneous_source_pair'
        normalization = 'positive determinant phase multiplier divided by positive pair norm'
        sine_over_axis_norm = Y/R
    if raw_norm.sign() < 0:
        raise ArithmeticError('The selected source vector norm is negative')
    native = dict(tower=t, raw_u=raw_u, raw_v=raw_v,
                  common_norm_squared=raw_norm, physical_common_norm_squared=physical_norm,
                  w=w, zu_squared=zu2, zu=zu, qplus=qp, qminus=qm, v0=v0, v1=v1,
                  exact_zero_pair=pair_zero,
                  control_cosine=zu2[0], control_sine_over_raw_axis_norm=sine_over_axis_norm)
    proof = dict(t.evidence, method='source9_raw_sector_selected_quadratic_tower',
                 determinant_phase_branch=phase_branch, equal_trace_branch=branch,
                 linked_phase_reality_checked_in_selected_tower=True,
                 linked_sector_unit_norms_checked_in_selected_tower=True,
                 pair_zero_checked_before_positive_root_division=True,
                 equal_trace_identity_checked_in_selected_tower=True,
                 common_vector_norm_checked_before_export=True,
                 conjugator_axis_positive_scale=normalization,
                 composed_sector_minimal_polynomial_import_used=False,
                 exact_value_changed=False)
    t._event('equal_trace_tower_native_completed', branch=branch,
             selected_positive_roots=len(t.radicands))
    if not export_outputs:
        return dict(native_state=native), proof
    output = {}
    for key, value in (('w', w), ('zu_squared', zu2), ('zu', zu)):
        t._event('equal_trace_tower_export_started', output_key=key)
        output[key] = s.Complex(t.export(value[0]), t.export(value[1]))
    for key, value in (('qplus', qp), ('qminus', qm), ('v0', v0), ('v1', v1),
                       ('conjugator_raw_u', raw_u), ('conjugator_raw_v', raw_v)):
        t._event('equal_trace_tower_export_started', output_key=key)
        output[key] = [t.export(x) for x in value]
    output.update(common_scalar=output['v0'][0],
                  conjugator_raw_norm_squared=t.export(raw_norm),
                  common_vector_norm_squared=t.export(physical_norm),
                  native_state=native)
    t._event('equal_trace_tower_exports_completed')
    return output, proof


def joint_source_sector_rotations(e, f, coefficients, raw_P, raw_Q,
                                  raw_gram_axes, *, progress=None,
                                  with_evidence=False, export_outputs=True,
                                  auxiliary=None):
    """Source sector construction and equal-trace rotation from raw inputs.

    This entry evaluates the noncentral-quaternion branch of Section 9.1.
    The caller keeps the original central branch when ``raw_Q[1:]`` is zero.
    Four or fewer selected positive radicals suffice: the P and Q norms,
    the common Gram norm, and either the prescribed half-circle cosine or
    the quaternion-vector norm at the exact antipodal pole. The latter
    cancels from every generic q-axis sine product before multiplication.
    """
    e, f = [list(row) for row in e], [list(row) for row in f]
    raw_P, raw_Q = list(raw_P), list(raw_Q)
    grams = [list(row) for row in raw_gram_axes]
    if (len(e) != 4 or len(f) != 4 or any(len(row) != 4 for row in e+f)
            or len(coefficients) != 4 or len(raw_P) != 3 or len(raw_Q) != 4
            or len(grams) != 2 or any(len(row) != 3 for row in grams)):
        raise ValueError('Incorrect raw source-sector dimensions')
    values = {}
    for label, rows in (('e', e), ('f', f), ('gram', grams)):
        for i, row in enumerate(rows):
            for j, value in enumerate(row):
                values[label, i, j] = s.Real(value)
    for label, row in (('P', raw_P), ('Q', raw_Q)):
        for j, value in enumerate(row):
            values[label, j] = s.Real(value)
    for i, value in enumerate(coefficients):
        value = s.Complex(*value) if isinstance(value, (list, tuple)) else s.Complex(value)
        values['coefficient', i, 0] = value.real
        values['coefficient', i, 1] = value.imag
    if auxiliary is not None:
        if set(auxiliary) != {'D', 'zV'}:
            raise ValueError('The native trace-row auxiliary input requires D and zV')
        d_input = as_matrix(auxiliary['D'])
        if d_input.shape != (4, 4):
            raise ValueError('The source trace-row D must be order four')
        for i in range(4):
            for j in range(4):
                values['aux_D', i, j, 0] = d_input[i, j].real
                values['aux_D', i, j, 1] = d_input[i, j].imag
        z_input = s.Complex(auxiliary['zV'])
        values['aux_zV', 0], values['aux_zV', 1] = z_input.real, z_input.imag
    ctx = JointRealField(values, progress=progress)
    zero, one = ctx.domain(0), ctx.domain(1)
    E = [[ctx.values['e', i, j] for j in range(4)] for i in range(4)]
    F = [[ctx.values['f', i, j] for j in range(4)] for i in range(4)]
    gram = [[ctx.values['gram', i, j] for j in range(3)] for i in range(2)]
    P = [ctx.values['P', j] for j in range(3)]
    Q = [ctx.values['Q', j] for j in range(4)]
    dot = lambda a, b: sum((x*y for x, y in zip(a, b)), zero)
    cross = lambda a, b: [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
    P2, Q2, B, G = dot(P, P), dot(Q, Q), dot(Q[1:], Q[1:]), dot(gram[0], gram[0])
    if P2.is_zero() or Q2.is_zero() or B.is_zero() or G.is_zero():
        raise ValueError('The raw noncentral source-sector norms must be nonzero')
    A = dot(gram[0], Q[1:])
    if dot(gram[1], gram[1]) != G or dot(gram[1], Q[1:]) != A:
        raise ValueError('The original root must give equal Gram norms and projections')
    D = G*B-A*A
    c2 = one if D.is_zero() else (D+B*dot(gram[0], gram[1])-A*A)/(2*D)
    roots = {'P_norm': P2, 'Q_norm': Q2, 'Gram_norm': G}
    if c2.is_zero():
        roots['Q_vector_norm'] = B
    elif c2 != one:
        roots['half_circle_cosine'] = c2
    ring = QuadraticRadicalAlgebra(ctx, roots)
    C = ring.constant
    Z, O = C(zero), C(one)
    pn, qn, gn = [ring.generator(name) for name in ('P_norm', 'Q_norm', 'Gram_norm')]
    pi, qi, gi = pn/P2, qn/Q2, gn/G
    p, qv = [C(x) for x in P], [C(x) for x in Q[1:]]
    q0 = C(Q[0])
    dotr = lambda a, b: sum((x*y for x, y in zip(a, b)), Z)
    addv = lambda a, b: [x+y for x, y in zip(a, b)]
    scale = lambda a, b: [x*b for x in a]
    if c2.is_zero():
        c, tau = Z, ring.generator('Q_vector_norm')/B
    elif c2 == one:
        c, tau = O, Z
    else:
        c = ring.generator('half_circle_cosine')
        # Im(z_d^2)/||Q_v||, after the common positive axis norm cancels.
        triple = dot(Q[1:], cross(gram[0], gram[1]))
        tau = c*(-triple/(2*D*c2))
    first, second = [[C(x) for x in row] for row in gram]
    if c2 == one:
        halfway = first
    elif c2.is_zero():
        halfway = addv(scale(qv, A/B), scale(cross(qv, first), -tau))
    else:
        numerator = addv(scale(addv(first, second), B), scale(qv, 2*(c-1)*A))
        halfway = scale(numerator, c/(2*B*c2))
    m_numerator = addv(addv(scale(halfway, q0), scale(cross(qv, halfway), -1)),
                         scale(qv, (qn-q0)*(A/B)))
    m = scale(m_numerator, qi*gi)
    if not ring.prove_zero(dotr(m, m)-1):
        raise ArithmeticError('The retained source midpoint is not a unit axis')
    # Rv F Rv, expressed through Q/||Q||. Rationalize only its known
    # nonzero denominator B=||Q_v||²; no normalized spinor is imported.
    transformed = []
    for row in F:
        reading = dot(Q[1:], row[1:])
        scalar = C(Q[0]*row[0]+reading)*qi
        factor = qi*(C(row[0])+(qn-q0)*(reading/B))
        transformed.append([scalar]+addv([C(x) for x in row[1:]], scale(qv, -factor)))
    def qmul(a, b):
        crossed = cross(a[1:], b[1:])
        return [a[0]*b[0]-dotr(a[1:], b[1:])] + [a[0]*b[j+1]+b[0]*a[j+1]-crossed[j]
                                                         for j in range(3)]
    def cmul(a, b):
        return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
    def cscale(a, value):
        return a[0]*value, a[1]*value
    ppure, qpure = [Z]+scale(p, pi), [Z]+qv
    sectors = [[(Z, Z) for _ in range(4)] for _ in range(2)]
    for i, (erow, frow) in enumerate(zip(E, transformed)):
        erow = [C(x) for x in erow]
        eref = [erow[0]]+addv(scale(p, 2*dotr(p, erow[1:])/P2), scale(erow[1:], -1))
        fref = [frow[0]]+addv(scale(qv, 2*dotr(qv, frow[1:])/B), scale(frow[1:], -1))
        pe, ep = qmul(ppure, erow), qmul(erow, ppure)
        qf, fq = qmul(qpure, frow), qmul(frow, qpure)
        coefficient = (C(ctx.values['coefficient', i, 0]), C(ctx.values['coefficient', i, 1]))
        for index, sign in enumerate((1, -1)):
            traces = [(v[0], sign*dotr(m, v[1:])) for v in (frow, fref, qf, fq)]
            w0 = cscale(cmul(coefficient, traces[0]), (1+c)/2)
            w1 = cscale(cmul(coefficient, traces[1]), (1-c)/2)
            w2 = cscale(cmul(coefficient, traces[2]), tau/2)
            w3 = cscale(cmul(coefficient, traces[3]), tau/2)
            weights = (w0, w1, (w2[1], -w2[0]), (-w3[1], w3[0]))
            for j in range(4):
                value = sectors[index][j]
                for weight, vector in zip(weights, (erow, eref, pe, ep)):
                    value = _add(value, cscale(weight, vector[j]))
                sectors[index][j] = value
    ctx._event('source_sector_radical_contractions_completed', radical_count=len(roots))
    tower, native, native_axis, convert = _radical_sector_tower(ring, sectors, P)
    output, proof = _equal_trace_tower(tower, native_axis, native[0], native[1],
                                      export_outputs=export_outputs)
    state = output['native_state']
    state['source_native_axes'] = dict(raw_P=native_axis,
        raw_Q=[tower(x) for x in Q], m=[convert(x) for x in m],
        pair_cosine=convert(c), pair_sine_over_raw_q_norm=convert(tau),
        Q_norm=convert(qn), P_norm=convert(pn))
    if auxiliary is not None:
        state['trace_row'], trace_proof = source_trace_row_in_tower(state, ctx)
        proof['trace_row_evaluation'] = trace_proof
    proof.update(source_input_evaluation='raw_e_f_coefficients_P_Q_Gram_before_sector_expansion',
                 source_sector_radical_count=len(roots),
                 source_sector_embedding=dict(method='selected_quadratic_tower',
                    composed_sector_minimal_polynomial_import_used=False,
                    primitive_field_membership_or_factorization_used=False,
                    primitive_join_avoidance_scope='selected quadratic extensions only; initial base-field construction is retained in tower provenance'),
                 source_noncentral_branch_preserved=True,
                 original_degree_seven_common_projection_checked=True)
    return (output, proof) if with_evidence else output


def _source_spin_trace_data(context):
    """Ten Pauli traces of each original k0/k1, entirely in the base field."""
    K = context.domain
    zero, one = K(0), K(1)
    zz, oo, ii = (zero, zero), (one, zero), (zero, one)
    d = [[(context.values['aux_D', i, j, 0], context.values['aux_D', i, j, 1])
          for j in range(4)] for i in range(4)]
    dh = [[_conj(d[j][i]) for j in range(4)] for i in range(4)]
    yy_signs = (-1, 1, 1, -1)
    spin = [[tuple(yy_signs[i]*yy_signs[j]*x for x in dh[3-j][3-i])
             for j in range(4)] for i in range(4)]
    def product(a, b):
        out = []
        for i in range(4):
            row = []
            for j in range(4):
                value = zz
                for k in range(4):
                    value = _add(value, _mul(a[i][k], b[k][j]))
                row.append(value)
            out.append(row)
        return out
    k0 = product(dh, spin)
    signs = (1, -1, -1, 1)
    k1 = product([[tuple(signs[j]*x for x in dh[i][j]) for j in range(4)] for i in range(4)], spin)
    paulis = (((zz, oo), (oo, zz)),
              ((zz, (zero, -one)), (ii, zz)),
              ((oo, zz), (zz, (-one, zero))))
    traces = []
    for matrix in (k0, k1):
        scalar = zz
        for i in range(4):
            scalar = _add(scalar, matrix[i][i])
        tensor = []
        for a in paulis:
            row = []
            for b in paulis:
                value = zz
                for i in range(4):
                    for j in range(4):
                        weight = _mul(a[i//2][j//2], b[i%2][j%2])
                        value = _add(value, _mul(weight, matrix[j][i]))
                row.append(value)
            tensor.append(row)
        traces.append((scalar, tensor))
    return traces


def source_trace_row_in_tower(state, context):
    """Literal (9.6) by cyclic trace and doubled-involution Pauli contraction.

    No normalized q-axis is adjoined. Every occurrence of sin(d)*q uses
    sin(d)/||Q_v|| times raw Q_v, and the analogous local rotations use
    their homogeneous sine. This is the same trace row as the dense source
    expression, including both real/imaginary branches and their signs.
    """
    t = state['tower'];zero,one=t(0),t(1)
    data = state['source_native_axes']
    P, Q, m = data['raw_P'], data['raw_Q'], data['m']
    q = Q[1:]
    dot = lambda a,b:sum((x*y for x,y in zip(a,b)),zero)
    cross = lambda a,b:[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
    P2,B=dot(P,P),dot(q,q)
    cu,su=state['control_cosine'],state['control_sine_over_raw_axis_norm']
    cv=Q[0]/data['Q_norm'];q_inverse=1/data['Q_norm']
    cd,tau=data['pair_cosine'],data['pair_sine_over_raw_q_norm']
    tau_over_P=tau/data['P_norm']
    def rotate_p(a):
        reading=dot(P,a);cr=cross(P,a)
        return [cu*a[i]+(1-cu)*P[i]*reading/P2-su*cr[i] for i in range(3)]
    def rotate_q(a):
        reading=dot(q,a);cr=cross(q,a)
        return [cv*a[i]+(1-cv)*q[i]*reading/B+q_inverse*cr[i] for i in range(3)]
    def reflect(a,axis,norm):
        reading=dot(axis,a)
        return [2*axis[i]*reading/norm-a[i] for i in range(3)]
    rb=rotate_q(m);rqb=reflect(rb,q,B);qxb=cross(q,rb)
    raw_traces=_source_spin_trace_data(context)
    traces=[((t(scalar[0]),t(scalar[1])),
             [[(t(z[0]),t(z[1])) for z in row] for row in tensor])
            for scalar,tensor in raw_traces]
    zvr,zvi=context.values['aux_zV',0],context.values['aux_zV',1]
    cr,si=t(zvr*zvr-zvi*zvi),t(2*zvr*zvi)
    def cscale(z,a):return z[0]*a,z[1]*a
    def contraction(a,b,tensor):
        result=(zero,zero)
        for i in range(3):
            for j in range(3):
                result=_add(result,cscale(tensor[i][j],a[i]*b[j]))
        return result
    def times_i(z):return -z[1],z[0]
    # O=I: local tensors commute with Ed, leaving exactly Ed².
    scalar_values=[]
    for scalar,tensor in traces:
        scalar_values.append(_add(cscale(scalar,cd),
                                  times_i(cscale(contraction(P,q,tensor),tau_over_P))))
    row=[cr*scalar_values[0][1]+si*scalar_values[1][0]]
    for j in range(3):
        a=[one if i==j else zero for i in range(3)]
        ra=rotate_p(a);rpa=reflect(ra,P,P2);pxa=cross(P,ra)
        values=[]
        for scalar,tensor in traces:
            even=_sub(cscale(contraction(ra,rb,tensor),(1+cd)/2),
                      cscale(contraction(rpa,rqb,tensor),(1-cd)/2))
            odd=_sub(cscale(scalar,P[j]*dot(q,m)),contraction(pxa,qxb,tensor))
            values.append(_add(even,times_i(cscale(odd,tau_over_P))))
        # The original second matrix is i*T1 before trace_row is applied.
        row.append(cr*values[0][0]-si*values[1][1])
    evidence=dict(method='source9.6_cyclic_trace_and_doubled_Pauli_contractions',
        original_D_and_zV_retained=True,original_local_rotation_order_retained=True,
        source_real_imaginary_trace_signs_retained=True,
        normalized_quaternion_axis_radical_canceled_before_contraction=True,
        composed_four_by_four_tower_matrix_products_used=False,
        trace_row_kept_in_selected_tower=True,exact_value_changed=False)
    t._event('source_trace_row_tower_completed',zero_row=all(x.is_zero() for x in row))
    return row,evidence
