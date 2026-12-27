"""Directed-ball separation proofs before the total exact real predicates.

The pinned official FLINT generic-ring wrapper converts an exact selected
algebraic number to an enclosing Acb ball. Its ordered comparison succeeds
only when the whole real enclosure has that order. An inconclusive probe
always continues with the existing exact algebraic predicate; probe precision
is an effort parameter, never a tolerance or a stopping rule.
"""
from . import exact_scalar as scalar


def _directed_ball(value,bits,context):
    return (context(value._v.enclose(bits)) if scalar.is_deferred_raw(value._v)
            else context(value._v))


def _separated_ball_sign(value,bits):
    context=scalar._backend.ComplexField_acb(prec=bits)
    try:
        ball=_directed_ball(value,bits,context).re()
        if ball>0:return 1
        if ball<0:return -1
        if ball.is_zero():return 0
    except scalar._UNDECIDED:
        return None
    return None


def certified_real_sign(value,*,probe_bits=128,with_evidence=False):
    """Exactly sign a real algebraic value, using separation when available."""
    value=scalar.Real(value);probe_bits=int(probe_bits)
    if probe_bits<2:raise ValueError('At least two directed-ball bits are required')
    result=_separated_ball_sign(value,probe_bits)
    method='directed_ball_separation_or_exact_zero'
    if result is None:
        result=value.sign()
        method='total_exact_algebraic_fallback'
    witness={'method':method,'probe_precision_bits':probe_bits,
             'approximate_decision':False,'decision':result}
    return (result,witness) if with_evidence else result


def _separated_product_sign(values,bits):
    """Enclose a product without constructing its algebraic compositum."""
    context=scalar._backend.ComplexField_acb(prec=bits)
    try:
        product=context(1)
        imaginary_unit=context.i()
        for value in values:
            # Complex keeps these exact real components separately. Joining
            # them, or multiplying the exact factors first, would defeat the
            # purpose of this constructor-preserving evaluation.
            factor=(_directed_ball(value.real,bits,context)
                    +imaginary_unit*_directed_ball(value.imag,bits,context))
            product*=factor
        real_part=product.re()
        if real_part>0:return 1
        if real_part<0:return -1
    except scalar._UNDECIDED:
        return None
    return None


def certified_unit_product_sign(values,*,sign_identity,verify_identity=False,
                                probe_bits=64,with_evidence=False):
    """Select the sign of an exact product already proved to be +1 or -1.

    ``sign_identity`` must name the caller's algebraic constructor identity
    establishing that the literal product belongs to {-1,+1}. For example,
    four spectral square roots have a sign product because their squared
    product is the determinant of the special-unitary symmetric matrix.
    A caller-supplied label is a premise, not an independently checked proof;
    the returned evidence explicitly records that distinction.

    Each factor is enclosed with directed Acb arithmetic and only these balls
    are multiplied. The sign is accepted only when the entire real enclosure
    is separated from zero. Inconclusive enclosures cause unbounded precision
    doubling. The named nonzero-sign premise and convergent algebraic
    enclosures guarantee termination; there is no tolerance, midpoint choice,
    maximum precision, or success-shaped fallback. This is an exact sign
    decision, without forming a potentially expensive exact product field.

    ``verify_identity`` additionally constructs the literal exact product and
    checks the premise and final sign. It is intended for debug/audit cases.
    """
    if not isinstance(sign_identity,str) or not sign_identity.strip():
        raise ValueError('A named exact identity proving a sign product is required')
    bits=int(probe_bits)
    if bits<2:raise ValueError('At least two directed-ball bits are required')
    values=tuple(scalar.Complex(value) for value in values)
    literal=None
    if verify_identity:
        literal=scalar.Complex(1)
        for value in values:literal*=value
        if literal!=1 and literal!=-1:
            raise ValueError('The literal product is not +1 or -1')
    initial_bits=bits
    refinements=0
    while True:
        result=_separated_product_sign(values,bits)
        if result is not None:break
        bits*=2
        refinements+=1
    if verify_identity and literal!=result:
        raise ArithmeticError('Directed product separation disagrees with the exact product')
    witness={
        'method':'adaptive_directed_ball_product_sign_separation',
        'factor_count':len(values),'initial_precision_bits':initial_bits,
        'separating_precision_bits':bits,'precision_refinements':refinements,
        'sign_identity':sign_identity,'sign_identity_premise_supplied':True,
        'literal_sign_identity_checked':bool(verify_identity),
        'exact_product_constructed':bool(verify_identity),
        'approximate_decision':False,'decision':result,
    }
    return (result,witness) if with_evidence else result


def certified_nonzero_real_product_sign(values,*,nonzero_real_identity,
                                        verify_identity=False,probe_bits=64,
                                        with_evidence=False):
    """Sign an already established nonzero real product of exact factors.

    Unlike ``certified_unit_product_sign``, the product need not have unit
    magnitude. A KAK coordinate, for example, obeys
    ``(A_positive v)_i conjugate(w) = scale * norm(v) * OL[i,j]``.
    A positive exact squared magnitude proves this real product is nonzero;
    the strictly positive scale leaves its source sign unchanged.

    ``nonzero_real_identity`` names that caller-established constructor
    premise. It is recorded as a premise, never as an independently verified
    proof. Directed ball enclosures of the separate exact factors are refined
    without a precision cap until their product's real interval is wholly
    positive or negative. No midpoint or numerical tolerance selects a sign.
    The real/nonzero premise and convergence of the enclosures guarantee
    termination. Optional debug mode checks the literal product and premise.
    """
    if not isinstance(nonzero_real_identity,str) or not nonzero_real_identity.strip():
        raise ValueError('A named exact identity proving a nonzero real product is required')
    bits=int(probe_bits)
    if bits<2:raise ValueError('At least two directed-ball bits are required')
    values=tuple(scalar.Complex(value) for value in values)
    literal=None
    if verify_identity:
        literal=scalar.Complex(1)
        for value in values:literal*=value
        if literal.imag!=0 or literal.real==0:
            raise ValueError('The literal product is not real and nonzero')
    initial_bits=bits;refinements=0
    while True:
        result=_separated_product_sign(values,bits)
        if result is not None:break
        bits*=2;refinements+=1
    if verify_identity and literal.real.sign()!=result:
        raise ArithmeticError('Directed product separation disagrees with the exact product')
    witness={
        'method':'adaptive_directed_ball_nonzero_real_product_sign_separation',
        'factor_count':len(values),'initial_precision_bits':initial_bits,
        'separating_precision_bits':bits,'precision_refinements':refinements,
        'nonzero_real_identity':nonzero_real_identity,
        'nonzero_real_identity_premise_supplied':True,
        'literal_nonzero_real_identity_checked':bool(verify_identity),
        'exact_product_constructed':bool(verify_identity),
        'unit_magnitude_required':False,'approximate_decision':False,
        'decision':result,
    }
    return (result,witness) if with_evidence else result
