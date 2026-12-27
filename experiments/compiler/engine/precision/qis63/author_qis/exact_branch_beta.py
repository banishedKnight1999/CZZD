"""Retain one exact square root in manuscript equation (7.42).

The two real readings are u = (d cross r)_y and v = -r_y.  Replace only
the assignment to zbeta inside exact_left_recovery.conjugate_pair_recovery
with the following call, importing exact_left_beta from this module.

    zbeta = exact_left_beta(cross(d, relvec)[1], -relvec[1],
                            ar=ar, sqrt_nonnegative=sqrt_nonnegative)

Continue to use that same zbeta in Ebeta, both sectors and the inverse
rotation in the emitted word. No KAK, determinant or center root is changed.

The callback API expects exact real arithmetic. interval(value, bits) must
produce rational lower and upper bounds of width at most 2**(-bits).
sqrt_nonnegative(radicand, identity=...) supplies the nonnegative root.
The callbacks and any explicitly stated unit-circle premise are trusted
inputs. The returned evidence records the operations and their premises.
"""
from fractions import Fraction
from numbers import Rational


def _bound(q):
    if isinstance(q, bool) or not isinstance(q, Rational):
        raise TypeError("An exact rational interval endpoint is required")
    return Fraction(q)


def _chart(x, interval):
    # Four bits already suffice for the two overlapping regions. Widen the
    # supplied bounds to the nearest exterior 1/64 grid points so large native
    # algebraic inputs need only short integer strings in the proof record.
    lo, hi = map(_bound, interval(x, 4))
    if not lo <= hi or hi-lo > Fraction(1, 16):
        raise ValueError("Expected ordered real bounds of width at most 1/16")
    if lo > 1 or hi < -1:
        raise ValueError("The supplied enclosure excludes every unit-circle real part")
    lo = Fraction((64*lo)//1, 64)
    hi = Fraction(-((-64*hi)//1), 64)
    if lo >= Fraction(-1, 2):
        return True, lo, hi, (1+lo)/2
    # Width <= 1/16 + 2/64 < 1, so lo < -1/2 implies hi < 1/2.
    if hi > Fraction(1, 2):
        raise ArithmeticError("Failed to certify a stable circle chart")
    return False, lo, hi, (1-hi)/2


def retained_circle_sqrt(x, y, *, interval, sqrt_nonnegative, unit_identity=None,
                         is_zero=lambda a: a == 0, with_evidence=False):
    """Take a consistently retained square root of an exact unit circle.

    Coordinates (a,b) satisfy a*a-b*b=x, 2*a*b=y and a*a+b*b=1. The
    selected chart is allowed to return the negative of the principal root.
    Pass a named construction premise to avoid re-expanding the unit norm.
    """
    if unit_identity is None:
        if not is_zero(x*x+y*y-1):
            raise ValueError("The circle must have unit squared norm")
    elif not isinstance(unit_identity, str) or not unit_identity.strip():
        raise ValueError("A unit-circle construction premise must be named")
    north, lo, hi, bound = _chart(x, interval)
    # Multiplying by a Fraction also keeps ordinary integer inputs exact.
    if north:
        a = sqrt_nonnegative((1+x)*Fraction(1, 2),
                             identity="The north chart proves (1+x)/2 >= 1/4")
        b = y/(2*a)
    else:
        b = sqrt_nonnegative((1-x)*Fraction(1, 2),
                             identity="The south chart proves (1-x)/2 >= 1/4")
        a = y/(2*b)
    if not with_evidence:
        return a, b
    return (a, b), {
        "chart": "north" if north else "south",
        "chart_test": "lower >= -1/2" if north else "lower < -1/2 and upper < 1/2",
        "x_enclosure": [str(lo), str(hi)],
        "selected_radicand_lower_bound": str(bound),
        "selected_positive_coordinate": "real" if north else "imag",
        "selected_coordinate_lower_bound": "1/2",
        "division_denominator_lower_bound": "1",
        "unit_circle_identity": unit_identity,
        "unit_norm_recomputed": unit_identity is None,
        "root_square_expanded_in_constructor": False,
        "pole_equality_test_used": False,
        "principal_sign_required": False,
    }


def beta_direction(u, v, *, interval, sqrt_nonnegative, one=Fraction(1),
                   is_zero=lambda a: a == 0, with_evidence=False):
    """Solve (7.42) using the two exact real readings and a retained sign."""
    n2 = u*u + v*v
    if is_zero(n2):
        pair = (one, one-one)
        chart = {"chart": "identity", "both_readings_zero": True}
    else:
        norm = sqrt_nonnegative(n2, identity="A nonzero sum of two real squares is positive")
        pair, chart = retained_circle_sqrt(
            u/norm, v/norm, interval=interval, sqrt_nonnegative=sqrt_nonnegative,
            unit_identity="The two real readings share their positive Euclidean norm",
            with_evidence=True)
        chart["both_readings_zero"] = False
    if not with_evidence:
        return pair
    return pair, {
        "source": ["6.2", "7.42"],
        "readings": ["(d cross r)_y", "-r_y"],
        "zero_predicate": "u*u+v*v == 0",
        "phase_contract": "Use the same root in both E(beta) factors and its conjugate in the inverse",
        **chart,
    }


def exact_left_beta(u, v, *, ar, sqrt_nonnegative, with_evidence=False):
    """Adapter for the exact runtime in the author_qis source compiler."""
    from .exact_branch_bounds import bounds
    (a, b), evidence = beta_direction(
        ar.mpf(u), ar.mpf(v), one=ar.mpf(1),
        interval=lambda q, bits: bounds(q,bits),
        sqrt_nonnegative=sqrt_nonnegative, with_evidence=True)
    zbeta = ar.mpc(a, b)
    return (zbeta, evidence) if with_evidence else zbeta
