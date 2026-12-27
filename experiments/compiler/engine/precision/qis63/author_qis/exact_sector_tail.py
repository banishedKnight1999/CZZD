"""The source RIGHT quaternion tail inside its retained exact real tower.

This evaluates the same selected quaternion square root, transported sector,
trace-canceling rotation and linked spectator half-root as Section 9. The
source central and zero-pair branches are retained literally. No expanded
algebraic coordinate is imported between these related operations.
"""
from .exact_scalar import Real, Complex


def _dot(tower, a, b):
    return sum((x*y for x, y in zip(a, b)), tower(0))


def _cross(a, b):
    return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0]]


def _multiply(tower, a, b):
    cross = _cross(a[1:], b[1:])
    return [a[0]*b[0]-_dot(tower, a[1:], b[1:])]+[
        a[0]*b[j+1]+b[0]*a[j+1]-cross[j] for j in range(3)]


def _circle_root(tower, value, label):
    """The source principal half-root; exactly -1 selects exactly +i."""
    real, imag = value
    if (1+real).is_zero():
        return (tower(0), tower(1)), 'negative_real_pole_positive_imaginary_root'
    if imag.is_zero():
        # The supplied unit-circle identity and real != -1 prove real=+1.
        # Do not hide that exact source pole behind a redundant radical.
        return (tower(1), tower(0)), 'principal_positive_real_half_root'
    positive = tower.sqrt((1+real)/2, name=label)
    return (positive, imag/(2*positive)), 'principal_positive_real_half_root'


def _pair_circle(tower, x, y, label):
    if y.is_zero():
        direction = x.sign()
        if direction == 0:
            return (tower(1), tower(0)), 'exact_zero_pair_maps_to_one', tower(0)
        return (tower(direction), tower(0)), 'nonzero_pair_positive_norm', abs(x)
    norm_squared = x*x+y*y
    if norm_squared.is_zero():
        return (tower(1), tower(0)), 'exact_zero_pair_maps_to_one', tower(0)
    norm = tower.sqrt(norm_squared, name=label)
    return (x/norm, y/norm), 'nonzero_pair_positive_norm', norm


def source_quaternion_tail(state, *, with_evidence=False, export_outputs=False,
                           verify_identities=True, progress=None):
    """Complete the literal source quaternion tail in ``state['tower']``.

    The state supplies the already selected native conjugator quaternion,
    ``v0`` and linked circle ``w``. With ``export_outputs=False`` the output
    consists of native real vectors and native complex coordinate pairs. Use
    :func:`export_quaternion_tail` to export only the later required fields.
    The output and evidence are also retained in the state for downstream use.
    """
    tower = state['tower']; zero, one = tower(0), tower(1)
    q = [tower(x) for x in state['conjugator_native_quaternion']]
    value = [tower(x) for x in state['v0']]
    w = tuple(tower(x) for x in state['w'])
    if len(q) != 4 or len(value) != 4 or len(w) != 2:
        raise ValueError('The source quaternion tail has incompatible coordinates')
    def event(name, **data):
        if progress is not None:
            progress('source_quaternion_tail_'+name, data)
    event('started')
    if verify_identities:
        if (_dot(tower, q, q) != one or _dot(tower, value, value) != one
                or w[0]*w[0]+w[1]*w[1] != one):
            raise ValueError('The source quaternion tail requires unit input coordinates')
    root_count_before = len(tower.radicands)
    norm_squared = one-q[0]*q[0]
    central = norm_squared.is_zero()
    if central:
        axis = [zero, zero, one]
        if q[0] == one:
            zgamma, qgamma = (one, zero), [one, zero, zero, zero]
            quaternion_root_branch = 'positive_central_quaternion_axis_Z'
        elif q[0] == -one:
            zgamma, qgamma = (zero, one), [zero, zero, zero, one]
            quaternion_root_branch = 'negative_central_quaternion_root_positive_iZ'
        else:
            raise ArithmeticError('A scalar source unit quaternion is not a sign')
        zgamma2 = (q[0], zero)
        vector_norm = zero
    else:
        vector_norm = tower.sqrt(norm_squared, name='source_gamma_vector_norm')
        axis = [x/vector_norm for x in q[1:]]
        zgamma2 = (q[0], vector_norm)
        zgamma, _ = _circle_root(tower, zgamma2, 'source_gamma_principal_half_root')
        qgamma = [zgamma[0]]+[x/(2*zgamma[0]) for x in q[1:]]
        quaternion_root_branch = 'noncentral_source_quaternion_positive_half_root'
    event('quaternion_root_completed', branch=quaternion_root_branch)

    # Literal _conjugate_by_square_root, retaining the prescribed -I pole.
    if q[0] == -one:
        transported_vector = [-value[1], -value[2], value[3]]
        transport_branch = 'negative_central_positive_iZ_conjugation'
    else:
        reading = _dot(tower, q[1:], value[1:])/(1+q[0])
        cross = _cross(q[1:], value[1:])
        transported_vector = [q[0]*value[j+1]+q[j+1]*reading-cross[j]
                              for j in range(3)]
        transport_branch = 'source_half_angle_conjugation_identity'
    qt = [value[0]]+transported_vector
    event('sector_transport_completed', branch=transport_branch)

    # Literal _trace_cancel_rotation, before any shared radical is exported.
    if central:
        reading = _dot(tower, axis, qt[1:])
        zalpha2, pair_branch, pair_norm = _pair_circle(tower, reading, qt[0],
                                                     'source_alpha_central_pair_norm')
        pair_zero = pair_branch == 'exact_zero_pair_maps_to_one'
        zalpha, alpha_root_branch = _circle_root(tower, zalpha2,
                                                'source_alpha_principal_half_root')
        qalpha = [zalpha[0]]+[zalpha[1]*x for x in axis]
        alpha_branch = 'central_axis_Z_'+pair_branch
    else:
        reading = _dot(tower, q[1:], qt[1:])
        exact_real_pair = qt[0].is_zero()
        pair_norm_squared = (None if exact_real_pair else
                             reading*reading+norm_squared*qt[0]*qt[0])
        pair_zero = reading.is_zero() if exact_real_pair else pair_norm_squared.is_zero()
        if pair_zero:
            pair_norm = zero
            zalpha = zalpha2 = (one, zero)
            qalpha = [one, zero, zero, zero]
            alpha_branch = 'exact_zero_homogeneous_pair_maps_to_one'
            alpha_root_branch = 'unit_circle_one'
        elif exact_real_pair:
            # This is the same source pair with zero imaginary coordinate.
            # Its positive norm is abs(reading); preserve the +i half-root
            # at a negative real pair without adding fields for sqrt(t²).
            direction = reading.sign()
            pair_norm = reading if direction > 0 else -reading
            zalpha2 = (tower(direction), zero)
            if direction > 0:
                zalpha = (one, zero); qalpha = [one, zero, zero, zero]
                alpha_branch = 'nonzero_homogeneous_source_pair'
                alpha_root_branch = 'principal_positive_real_half_root'
            else:
                zalpha = (zero, one); qalpha = [zero]+list(axis)
                alpha_branch = 'negative_real_pair_positive_imaginary_half_root'
                alpha_root_branch = 'negative_real_pole_positive_imaginary_root'
        else:
            pair_norm = tower.sqrt(pair_norm_squared, name='source_alpha_homogeneous_pair_norm')
            zalpha2 = (reading/pair_norm, vector_norm*qt[0]/pair_norm)
            zalpha, alpha_root_branch = _circle_root(tower, zalpha2,
                                                    'source_alpha_principal_half_root')
            if zalpha[0].is_zero():
                qalpha = [zero]+[x/vector_norm for x in q[1:]]
                alpha_branch = 'negative_real_pair_positive_imaginary_half_root'
            else:
                factor = qt[0]/(2*pair_norm*zalpha[0])
                qalpha = [zalpha[0]]+[factor*x for x in q[1:]]
                alpha_branch = 'nonzero_homogeneous_source_pair'
    event('trace_cancel_rotation_completed', branch=alpha_branch)

    zbeta, beta_root_branch = _circle_root(tower, (w[0], -w[1]),
                                          'source_beta_linked_principal_half_root')
    event('linked_beta_root_completed', branch=beta_root_branch)
    # Source sandwich with its half-root eliminated before evaluation:
    # h_v=v+a*(R-t)/r², R²=t²+r²*w². The trace is exactly zero by
    # the defining pair (t,r*w). The central source uses a=Z,r²=1.
    # A zero pair maps to the identity, with w=t=0 and unchanged vector.
    if pair_zero:
        h_vector = list(qt[1:])
    else:
        raw_axis = axis if central else q[1:]
        squared_axis_norm = one if central else norm_squared
        numerator = pair_norm-reading
        if numerator.is_zero():
            h_vector = list(qt[1:])
        else:
            factor = numerator/squared_axis_norm
            h_vector = [qt[j+1]+raw_axis[j]*factor for j in range(3)]
    h_quaternion = [zero]+h_vector
    output = dict(tower=tower, n=axis, zgamma=zgamma, zgamma2=zgamma2,
                  qgamma=qgamma, qt=qt, zalpha=zalpha, zalpha2=zalpha2,
                  qalpha=qalpha, zbeta=zbeta, h0=h_quaternion[1:],
                  h_quaternion=h_quaternion)
    event('relative_sandwich_completed')
    if verify_identities:
        event('identity_verification_started')
        gamma_square = _multiply(tower, qgamma, qgamma)
        transported = _multiply(tower, _multiply(tower, qgamma, value),
                                [qgamma[0]]+[-x for x in qgamma[1:]])
        h_literal = _multiply(tower, _multiply(tower, qalpha, qt), qalpha)
        if (gamma_square != q or transported != qt or h_literal != h_quaternion
                or _dot(tower, qalpha, qalpha) != one or not h_quaternion[0].is_zero()
                or _dot(tower, h_quaternion, h_quaternion) != one):
            raise ArithmeticError('The retained-tower quaternion tail changed a source identity')
        for circle, square in ((zgamma, zgamma2), (zalpha, zalpha2),
                               (zbeta, (w[0], -w[1]))):
            if (circle[0]*circle[0]-circle[1]*circle[1] != square[0]
                    or 2*circle[0]*circle[1] != square[1]):
                raise ArithmeticError('A source principal circle root changed its defining square')
        event('identity_verification_completed')
    evidence = dict(method='source9_quaternion_tail_in_retained_selected_tower',
        source_quaternion_root_branch=quaternion_root_branch,
        source_transport_branch=transport_branch,
        source_trace_cancel_branch=alpha_branch,
        source_alpha_half_root_branch=alpha_root_branch,
        source_linked_beta_half_root_branch=beta_root_branch,
        exact_central_and_zero_pair_decisions=True,
        negative_real_circle_root_is_positive_i=True,
        negative_central_quaternion_root_is_positive_iZ=True,
        relative_vector_evaluated_with_source_doubled_pair_identity=True,
        exactly_real_pair_resolved_before_redundant_radicals=True,
        unit_input_premises_supplied=True,
        input_unit_norms_checked=bool(verify_identities),
        quaternion_root_transport_sandwich_and_circle_squares_checked=bool(verify_identities),
        expanded_algebraic_reimport_used=False,
        selected_positive_roots_added=len(tower.radicands)-root_count_before,
        approximate_decisions_or_changed_source_values=False,
        tower=tower.evidence)
    state['quaternion_tail_native'] = output
    state['quaternion_tail_evidence'] = evidence
    event('completed', **evidence)
    result = export_quaternion_tail(output, progress=progress) if export_outputs else output
    return (result, evidence) if with_evidence else result


_CIRCLE_KEYS = frozenset(('zgamma', 'zgamma2', 'zalpha', 'zalpha2', 'zbeta'))
_VECTOR_KEYS = frozenset(('n', 'qgamma', 'qt', 'qalpha', 'h0', 'h_quaternion'))


def export_quaternion_tail(native, keys=None, *, progress=None, canonical=False):
    """Export requested tail fields once, retaining every selected exact value."""
    keys = list(keys) if keys is not None else [
        'n', 'zgamma', 'zgamma2', 'qgamma', 'qt', 'zalpha', 'zalpha2',
        'qalpha', 'zbeta', 'h0', 'h_quaternion']
    if any(key not in _CIRCLE_KEYS | _VECTOR_KEYS for key in keys):
        raise ValueError('Unknown source quaternion-tail output key')
    cache = native.setdefault('_canonical_exported_outputs' if canonical else '_exported_outputs', {})
    tower = native['tower']
    export = (lambda value: Real._from_raw(tower.raw(value), checked=True)) if canonical else tower.export
    method = 'exact_selected_QQbar_canonical_value' if canonical else 'tower_default_exact_export'
    for key in keys:
        if key in cache:
            continue
        if progress is not None:
            progress('source_quaternion_tail_export_started', {'key': key, 'method': method})
        value = native[key]
        if key in _CIRCLE_KEYS:
            cache[key] = Complex(export(value[0]), export(value[1]))
        else:
            exported_coordinates = []
            for index, coordinate in enumerate(value):
                if progress is not None:
                    progress('source_quaternion_tail_export_coordinate_started',
                             {'key': key, 'index': index, 'method': method})
                exported_coordinates.append(export(coordinate))
                if progress is not None:
                    progress('source_quaternion_tail_export_coordinate_completed',
                             {'key': key, 'index': index, 'method': method})
            cache[key] = exported_coordinates
        if progress is not None:
            progress('source_quaternion_tail_export_completed', {'key': key, 'method': method})
    return {key: cache[key] for key in keys}
