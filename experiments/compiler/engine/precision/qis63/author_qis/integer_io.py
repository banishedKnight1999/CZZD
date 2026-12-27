"""Dependency-free exact integer/rational text beyond Python's digit cap.

Only bounded 1000-digit chunks pass through Python's decimal converters.  The
module does not change the process-wide ``int_max_str_digits`` setting and has
no numerical, FLINT, or compiler dependency, so saved-certificate verification
remains a pure Python integer calculation.
"""
from fractions import Fraction
from decimal import Decimal, InvalidOperation
import builtins
import re

_CHUNK_DIGITS=1000
_CHUNK_BASE=10**_CHUNK_DIGITS
_CANONICAL_INTEGER=re.compile(r"(?:0|-?[1-9][0-9]*)\Z")
_DECIMAL_NUMBER=re.compile(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?\Z")


def integer_text(value):
    """Return the canonical decimal representation of an exact Python int.

    ``bool`` is intentionally excluded, even though it subclasses ``int``.
    """
    if type(value) is not int:
        raise TypeError("An exact Python integer is required")
    negative=value<0
    value=abs(value)
    chunks=[]
    while value>=_CHUNK_BASE:
        value,remainder=divmod(value,_CHUNK_BASE)
        chunks.append(builtins.str(remainder).zfill(_CHUNK_DIGITS))
    result=builtins.str(value)+"".join(reversed(chunks))
    return "-"+result if negative else result


def integer_value(value):
    """Read an exact int or a canonical decimal string of arbitrary length.

    Reject booleans, whitespace, explicit plus signs, redundant leading zeros,
    and negative zero. These cannot enter a canonical saved integer witness.
    """
    if type(value) is int:
        return value
    if type(value) is not str:
        raise TypeError("An exact integer or canonical decimal string is required")
    if _CANONICAL_INTEGER.fullmatch(value) is None:
        raise ValueError("Expected a canonical decimal integer")
    negative=value.startswith("-")
    digits=value[1:] if negative else value
    result=0
    for start in range(0,len(digits),_CHUNK_DIGITS):
        part=digits[start:start+_CHUNK_DIGITS]
        result=result*10**len(part)+builtins.int(part)
    return -result if negative else result


def fraction_text(value):
    """Return canonical exact rational text, accepting only int or Fraction."""
    if type(value) is int:
        return integer_text(value)
    if not isinstance(value,Fraction):
        raise TypeError("An exact Python int or Fraction is required")
    numerator=integer_text(value.numerator)
    return numerator if value.denominator==1 else numerator+"/"+integer_text(value.denominator)


def fraction_value(value,denominator=None):
    """Parse an exact rational without capped decimal-int conversion.

    Integers and Fractions remain exact.  A ``N/D`` string uses canonical
    integer components and is normalized by Fraction.  Decimal/scientific
    strings and finite Decimal values use their exact integer ratio, independent
    of the Decimal arithmetic context.  Floats, booleans and nonfinite numbers
    are rejected.
    """
    if denominator is not None:
        return Fraction(integer_value(value),integer_value(denominator))
    if isinstance(value,Fraction):
        return value
    if type(value) is int:
        return Fraction(value)
    if isinstance(value,Decimal):
        if not value.is_finite():
            raise ValueError("Only finite exact rational values are accepted")
        return Fraction(*value.as_integer_ratio())
    if type(value) is not str:
        raise TypeError("An exact int, Fraction, Decimal or numeric string is required")
    if "/" in value:
        parts=value.split("/")
        if len(parts)!=2:
            raise ValueError("Expected exactly one rational separator")
        return Fraction(integer_value(parts[0]),integer_value(parts[1]))
    if _DECIMAL_NUMBER.fullmatch(value) is None:
        raise ValueError("Expected a finite exact decimal or scientific numeral")
    try:
        decimal=Decimal(value)
    except InvalidOperation as error:
        raise ValueError("Invalid exact decimal numeral") from error
    if not decimal.is_finite():
        raise ValueError("Only finite exact rational values are accepted")
    return Fraction(*decimal.as_integer_ratio())


def number_text(value):
    """Safe exact-number text; preserve built-in str for other object types."""
    if type(value) is int:
        return integer_text(value)
    if isinstance(value,Fraction):
        return fraction_text(value)
    return builtins.str(value)

