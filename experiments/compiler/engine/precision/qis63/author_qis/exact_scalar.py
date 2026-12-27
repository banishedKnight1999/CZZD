"""Selected exact algebraic scalars for manuscript Sections 12--14.

The default engine uses FLINT's ``qqbar`` domain: minimal polynomials and
certified isolating balls, with exact equality, zero and real-order predicates.
An optional shared Calcium algebraic field retains intermediate expressions;
any unresolved predicate or operation falls back to unlimited exact ``qqbar``.
There are no floating-point coefficient substitutions or tolerance decisions.
Load FLINT 3.6.0 directly or via the pinned python-flint 0.9.0 wheel. Its official Python
ctypes binding is vendored with only its shared-library loader adjusted. Runtime
version and element-size checks protect that ABI. Degree and coefficient-size
limits are explicitly disabled.

``AUTHOR_QIS_EXACT_ENGINE=calcium`` selects the shared-field engine before
module import. ``AUTHOR_QIS_CA_USE_GB=0`` disables its optional Gröbner basis
simplifier; this changes representation effort only, never acceptance rules.

``interval(bits)`` uses an *exact floor*, rather than a displayed decimal
approximation.  Consequently its rational endpoints really enclose the selected
algebraic number.  Formatting a value is diagnostic only.
"""
from __future__ import annotations

from fractions import Fraction
from functools import total_ordering
import os
import re
from math import isqrt as _integer_sqrt
from .integer_io import integer_text, integer_value, fraction_text, fraction_value, number_text

from . import _flint_ctypes as _backend
flint = _backend._python_flint  # absent when using the direct native library

_DEFERRED_TYPES=()


def is_deferred_raw(value):
    return isinstance(value,_DEFERRED_TYPES)
import ctypes as _ctypes

_backend.QQbar.set_limits(deg_limit=-1, bits_limit=-1)
_backend.AA.set_limits(deg_limit=-1, bits_limit=-1)
for _field in (_backend.QQbar, _backend.AA):
    if _backend.libgr.gr_ctx_sizeof_elem(_field._ref) != _ctypes.sizeof(_backend.qqbar_struct):
        raise ImportError("FLINT qqbar ABI size does not match its official binding")

# This declared predicate reads the exact isolator/sign; unlike extracting the
# imaginary algebraic part, it creates no new resultant or minimal polynomial.
# Signature: FLINT v3.6.0 src/qqbar.h, qqbar_is_real(const qqbar_t).
_backend.libflint.qqbar_is_real.argtypes = (_ctypes.POINTER(_backend.qqbar_struct),)
_backend.libflint.qqbar_is_real.restype = _ctypes.c_int
_backend.libflint.qqbar_is_rational.argtypes = (_ctypes.POINTER(_backend.qqbar_struct),)
_backend.libflint.qqbar_is_rational.restype = _ctypes.c_int

_ENGINE = os.environ.get("AUTHOR_QIS_EXACT_ENGINE", "qqbar")
if _ENGINE not in ("qqbar", "calcium"):
    raise ValueError("AUTHOR_QIS_EXACT_ENGINE must be qqbar or calcium")
_CA_USE_GB=os.environ.get("AUTHOR_QIS_CA_USE_GB","1")
if _CA_USE_GB not in ("0","1"):
    raise ValueError("AUTHOR_QIS_CA_USE_GB must be 0 or 1")
# This optional relation simplifier is configured before any fields are made.
# Disabling it changes representation/effort only: unresolved predicates still
# pass to the unlimited selected-algebraic QQbar fallback below.
_CA = (_backend.ComplexAlgebraicField_ca(use_gb=int(_CA_USE_GB))
       if _ENGINE == "calcium" else None)
_UNDECIDED = (NotImplementedError, _backend.Undecidable)
if _CA is not None:
    if _backend.libgr.gr_ctx_sizeof_elem(_CA._ref) != _ctypes.sizeof(_backend.ca_struct):
        raise ImportError("FLINT Calcium ABI size does not match its official binding")
    # FLINT v3.6.0 src/gr/ca.c defines GR_CA_CTX(ctx) as this public accessor.
    # The inert square root adjoins the same exact principal algebraic root
    # without eager conversion to a minimal polynomial or optional factoring.
    _CA_PTR = _backend.libgr.gr_ctx_data_as_ptr(_CA._ref)
    _backend.libflint.ca_sqrt_inert.argtypes = (
        _ctypes.POINTER(_backend.ca_struct), _ctypes.POINTER(_backend.ca_struct), _ctypes.c_void_p)
    _backend.libflint.ca_sqrt_inert.restype = None
    _backend.libflint.ca_is_unknown.argtypes = (_ctypes.POINTER(_backend.ca_struct),_ctypes.c_void_p)
    _backend.libflint.ca_is_unknown.restype = _ctypes.c_int


def _raw_sqrt(value):
    if is_deferred_raw(value):
        if value.sign()<0:return value.to_qqbar().sqrt()
        return value.sqrt_nonnegative(identity='Exact deferred real radicand sign checked nonnegative')
    if isinstance(value,_backend.ca) and value.parent() is _CA:
        result=_CA()
        _backend.libflint.ca_sqrt_inert(result._ref,value._ref,_CA_PTR)
        if not _backend.libflint.ca_is_unknown(result._ref,_CA_PTR):
            return result
        return _qq(value).sqrt()
    return value.sqrt()


def _qq(value):
    """Total exact algebraic fallback, bypassing optional Calcium limits."""
    if is_deferred_raw(value):return value.to_qqbar()
    try:
        return _backend.QQbar(value)
    except _UNDECIDED:
        # The serialized expression contains only the exact algebraic
        # constructors admitted by this module. QQbar has no degree/bit cap.
        return _backend.QQbar(value.fexpr(serialize=True))


def _raw_equal(left, right):
    if is_deferred_raw(left) or is_deferred_raw(right):
        context=(left if is_deferred_raw(left) else right).context
        try:return bool(context(left)==context(right))
        except ValueError:return bool(_qq(left)==_qq(right))
    try:
        return bool(left == right)
    except _UNDECIDED:
        return bool(_qq(left) == _qq(right))


def _raw_zero(value):
    try:
        return bool(value.is_zero())
    except _UNDECIDED:
        return bool(_qq(value).is_zero())


def _raw_binary(left, right, operation):
    if is_deferred_raw(left) or is_deferred_raw(right):
        context=(left if is_deferred_raw(left) else right).context
        try:left,right=context(left),context(right)
        except ValueError:return operation(_qq(left),_qq(right))
    try:
        return operation(left, right)
    except _UNDECIDED:
        return operation(_qq(left), _qq(right))


def _raw_unary(value, operation):
    try:
        return operation(value)
    except _UNDECIDED:
        return operation(_qq(value))


def _expression_data(expression):
    if expression.is_atom_integer():
        return {"integer":str(expression)}
    if expression.is_symbol():
        return {"symbol":str(expression)}
    if expression.is_atom():
        raise ValueError("Unsupported exact algebraic expression atom")
    return {"head":_expression_data(expression.head()),
            "arguments":[_expression_data(a) for a in expression.args()]}


def _restore_expression(data):
    if set(data)=={"integer"}:
        return _backend.fexpr(_domain_integer(_backend.ZZ,_parse_integer(data["integer"])))
    if set(data)=={"symbol"} and isinstance(data["symbol"],str):
        return _backend.fexpr(data["symbol"])
    if set(data)=={"head","arguments"} and isinstance(data["arguments"],list):
        return _restore_expression(data["head"])(*[_restore_expression(a) for a in data["arguments"]])
    raise ValueError("Invalid exact algebraic expression encoding")


def _is_real(value):
    if is_deferred_raw(value):return True
    if isinstance(value, _backend.ca):
        return _raw_equal(value, _raw_unary(value, lambda v: v.conj()))
    return bool(_backend.libflint.qqbar_is_real(value._ref))


_CA_QUADRATIC_IMPORTS={}
_CA_QUADRATIC_RADICALS=[]
_CA_QUADRATIC_RADICAL_CACHE_CAPACITY=64


def _positive_quadratic_radical(discriminant):
    """Reuse a proved rational-square class, with no integer factorization."""
    discriminant=abs(discriminant)
    if not _CA_QUADRATIC_RADICALS:
        _CA_QUADRATIC_RADICALS.append((1,_CA(1)))
    for previous,root in _CA_QUADRATIC_RADICALS:
        ratio=Fraction(discriminant,previous)
        numerator=_integer_sqrt(ratio.numerator)
        denominator=_integer_sqrt(ratio.denominator)
        if numerator*numerator==ratio.numerator and denominator*denominator==ratio.denominator:
            return root*(_domain_integer(_CA,numerator)/_domain_integer(_CA,denominator))
    result=_raw_sqrt(_domain_integer(_CA,discriminant))
    if len(_CA_QUADRATIC_RADICALS)<_CA_QUADRATIC_RADICAL_CACHE_CAPACITY:
        _CA_QUADRATIC_RADICALS.append((discriminant,result))
    return result


def _ca_quadratic_import(value):
    """Import a selected quadratic exactly without optional integer factoring.

    FLINT3.6.0 ca_set_qqbar factors a quadratic discriminant for a preferred
    presentation. That simplification is unnecessary: the quadratic formula
    with an inert principal square root gives the same exact selected value.
    The original QQbar sign fixes the conjugate; no ball midpoint is used.
    Return None for the rational and degree-greater-than-two native routes.
    """
    if _CA is None or not isinstance(value,_backend.qqbar):
        return None
    expression=value.fexpr(formula=False,root_index=True)
    polynomial,index=expression.args()
    coefficients=tuple(integer_value(str(c)) for c in polynomial.args())
    if len(coefficients)!=3:
        return None
    key=(coefficients,integer_value(str(index)))
    if key in _CA_QUADRATIC_IMPORTS:
        return _CA_QUADRATIC_IMPORTS[key]
    c,b,a=coefficients
    if a<0:a,b,c=-a,-b,-c
    discriminant=b*b-4*a*c
    if discriminant==0:
        raise ArithmeticError('An irreducible quadratic has a repeated root')
    radical=_positive_quadratic_radical(discriminant)
    if discriminant>0:
        center=(_domain_integer(_backend.QQbar,-b)
                /_domain_integer(_backend.QQbar,2*a))
        direction=1 if _qq(value)>center else -1
    else:
        radical=radical*_CA.i()
        direction=1 if _qq(value).im()>0 else -1
    result=(_domain_integer(_CA,-b)+direction*radical)/_domain_integer(_CA,2*a)
    # Check the selected embedding independently once, then retain the exact
    # complete-record cache. This avoids any dependence on a guessed formula.
    if _qq(result)!=_qq(value):
        raise ArithmeticError('Inert quadratic import changed the selected algebraic root')
    _CA_QUADRATIC_IMPORTS[key]=result
    return result


def _C(value=0):
    if is_deferred_raw(value):return value
    domain = _CA if _CA is not None else _backend.QQbar
    if isinstance(value,_backend.gr_elem) and value.parent() is domain:
        return value
    if isinstance(value, Fraction):
        return _domain_integer(domain,value.numerator) / _domain_integer(domain,value.denominator)
    if isinstance(value,int):
        return _domain_integer(domain,value)
    imported=_ca_quadratic_import(value)
    if imported is not None:return imported
    return domain(value)


def _R(value=0):
    if is_deferred_raw(value):return value
    domain = _CA if _CA is not None else _backend.AA
    if isinstance(value,_backend.gr_elem) and value.parent() is domain:
        return value
    if isinstance(value, Fraction):
        return _domain_integer(domain,value.numerator) / _domain_integer(domain,value.denominator)
    if isinstance(value,int):
        return _domain_integer(domain,value)
    imported=_ca_quadratic_import(value)
    if imported is not None:return imported
    return domain(value)


def _domain_integer(domain,value):
    """Import any Python integer without Python's decimal digit limit.

    FLINT's upstream generic binding uses ``str(int)`` for large integers.
    Build an exact ZZ value from 4096-bit chunks before domain conversion when
    that decimal conversion could exceed the interpreter's configured limit.
    No global interpreter setting is changed.
    """
    value=int(value)
    if value.bit_length() <= 4096:
        return domain(value)
    negative=value < 0
    remaining=abs(value)
    chunks=[]
    mask=(1<<4096)-1
    while remaining:
        chunks.append(remaining & mask)
        remaining >>= 4096
    integer=_backend.ZZ(0)
    base=_backend.ZZ(1<<4096)
    for chunk in reversed(chunks):
        integer=integer*base+_backend.ZZ(chunk)
    if negative:
        integer=-integer
    return domain(integer)


_P = _backend.PolynomialRing(_backend.QQbar)
gr = _backend.qqbar


def _parse_integer(text: str) -> int:
    """Parse FLINT's complete integer representation without Python's digit cap."""
    return integer_value(text)


def _integer(value: gr) -> int:
    # qqbar prints integers exactly, unlike its diagnostic algebraic decimals.
    exact_integer = _raw_unary(value, lambda v: _backend.ZZ(v))
    result = _parse_integer(str(exact_integer))
    if not _raw_equal(value, _C(result)):
        raise ArithmeticError("FLINT integer conversion failed its exact check")
    return result


def _rational(value) -> Fraction:
    if isinstance(value, Fraction):
        return value
    if isinstance(value, bool):
        return Fraction(int(value))
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        return fraction_value(value)
    # Exact SymPy/flint rational compatibility.  Never accept float or complex.
    if isinstance(value, (float, complex)):
        raise TypeError("Inexact float/complex coefficients are not accepted")
    if hasattr(value, "p") and hasattr(value, "q"):
        return Fraction(int(value.p), int(value.q))
    if flint is not None and isinstance(value, (flint.fmpz, flint.fmpq)):
        return _rational(repr(value))
    raise TypeError(f"Unsupported exact scalar input {type(value).__name__}")


def _coerce(value):
    if isinstance(value, (Real, Complex)):
        return value
    return Real(value)


def _known_parts(value):
    """Exact retained real/imaginary coordinates, without a projection call."""
    if isinstance(value,Real):
        return value,Real(0)
    parts=value._parts
    return parts if parts[0] is not None and parts[1] is not None else None


class _Arithmetic:
    __slots__ = ()

    def __add__(self, other):
        try:
            other = _coerce(other)
        except TypeError:
            return NotImplemented
        if isinstance(self,Complex) or isinstance(other,Complex):
            left,right=_known_parts(self),_known_parts(other)
            if left is not None and right is not None:
                return Complex(left[0]+right[0],left[1]+right[1])
        return _wrap(_raw_binary(_C(self._v), _C(other._v), lambda a,b:a+b),
                     known_real=isinstance(self,Real) and isinstance(other,Real))

    __radd__ = __add__

    def __sub__(self, other):
        try:
            other = _coerce(other)
        except TypeError:
            return NotImplemented
        if isinstance(self,Complex) or isinstance(other,Complex):
            left,right=_known_parts(self),_known_parts(other)
            if left is not None and right is not None:
                return Complex(left[0]-right[0],left[1]-right[1])
        return _wrap(_raw_binary(_C(self._v), _C(other._v), lambda a,b:a-b),
                     known_real=isinstance(self,Real) and isinstance(other,Real))

    def __rsub__(self, other):
        try:
            return _coerce(other) - self
        except TypeError:
            return NotImplemented

    def __mul__(self, other):
        try:
            other = _coerce(other)
        except TypeError:
            return NotImplemented
        if isinstance(self,Complex) or isinstance(other,Complex):
            left,right=_known_parts(self),_known_parts(other)
            if left is not None and right is not None:
                a,b=left;c,d=right
                return Complex(a*c-b*d,a*d+b*c)
        return _wrap(_raw_binary(_C(self._v), _C(other._v), lambda a,b:a*b),
                     known_real=isinstance(self,Real) and isinstance(other,Real))

    __rmul__ = __mul__

    def __truediv__(self, other):
        try:
            other = _coerce(other)
        except TypeError:
            return NotImplemented
        if other.is_zero():
            raise ZeroDivisionError("Exact algebraic denominator is zero")
        if isinstance(self,Complex) or isinstance(other,Complex):
            left,right=_known_parts(self),_known_parts(other)
            if left is not None and right is not None:
                a,b=left;c,d=right
                norm=c*c+d*d
                return Complex((a*c+b*d)/norm,(b*c-a*d)/norm)
        return _wrap(_raw_binary(_C(self._v), _C(other._v), lambda a,b:a/b),
                     known_real=isinstance(self,Real) and isinstance(other,Real))

    def __rtruediv__(self, other):
        try:
            return _coerce(other) / self
        except TypeError:
            return NotImplemented

    def __pow__(self, exponent):
        exponent = _coerce(exponent)
        if isinstance(exponent, Complex) and not exponent.imag.is_zero():
            raise TypeError("An algebraic exponent must be rational")
        rational = exponent.real.as_fraction()
        if rational < 0 and self.is_zero():
            raise ZeroDivisionError("Negative power of zero")
        if (isinstance(self,Complex) and rational.denominator==1
                and _known_parts(self) is not None):
            exponent=rational.numerator
            base=self if exponent>=0 else 1/self
            exponent=abs(exponent)
            value=Complex(1)
            while exponent:
                if exponent & 1:value=value*base
                exponent >>= 1
                if exponent:base=base*base
            return value
        known_real = isinstance(self,Real) and (rational.denominator == 1 or self.sign() >= 0)
        if is_deferred_raw(self._v):
            if rational.denominator==1:
                return _wrap(self._v**rational.numerator,known_real=True)
            denominator=rational.denominator
            if known_real and denominator & (denominator-1)==0:
                value=self._v
                for _ in range(denominator.bit_length()-1):
                    value=value.sqrt_nonnegative(identity='Exact nonnegative input and successive selected positive roots')
                return _wrap(value**rational.numerator,known_real=True)
            return _wrap(_qq(self._v)**_qq(_C(rational)),known_real=known_real)
        if _CA is not None and rational.denominator>1:
            denominator=rational.denominator
            if denominator & (denominator-1) == 0:
                value=_C(self._v)
                for _ in range(denominator.bit_length()-1):
                    value=_raw_sqrt(value)
                value=_raw_binary(value,_C(rational.numerator),lambda a,b:a**b)
            else:
                value=_qq(self._v)**_qq(_C(rational))
            return _wrap(value,known_real=known_real)
        return _wrap(_raw_binary(_C(self._v), _C(rational), lambda a,b:a**b),
                     known_real=known_real)

    def __neg__(self):
        if isinstance(self,Complex):
            parts=_known_parts(self)
            if parts is not None:return Complex(-parts[0],-parts[1])
        return _wrap(-self._v,known_real=isinstance(self,Real))

    def __pos__(self):
        return self

    def __abs__(self):
        if isinstance(self, Real):
            return self if self.sign() >= 0 else -self
        parts=_known_parts(self)
        if parts is not None:
            return sqrt_nonnegative(parts[0]*parts[0]+parts[1]*parts[1],
                                    identity="squared modulus is a sum of real squares")
        if isinstance(self._v,_backend.ca):
            conjugate=_raw_unary(self._v,lambda v:v.conj())
            norm_squared=_raw_binary(self._v,conjugate,lambda a,b:a*b)
            # z*conj(z) is exactly real and nonnegative for every input.
            return Real._from_raw(_raw_sqrt(norm_squared),checked=True)
        return Real._from_raw(_raw_unary(_C(self._v),abs),checked=True)

    def __bool__(self):
        return not self.is_zero()

    def __eq__(self, other):
        try:
            other=_coerce(other)
            if isinstance(self,Complex) or isinstance(other,Complex):
                left,right=_known_parts(self),_known_parts(other)
                if left is not None and right is not None:
                    return left[0]==right[0] and left[1]==right[1]
            return _raw_equal(_C(self._v), _C(other._v))
        except TypeError:
            return False

    __hash__ = None

    def is_zero(self):
        if isinstance(self,Complex):
            parts=_known_parts(self)
            if parts is not None:return parts[0].is_zero() and parts[1].is_zero()
        return _raw_zero(self._v)

    def is_one(self):
        return self==1

    def conjugate(self):
        if isinstance(self, Real):
            return self
        parts=_known_parts(self)
        if parts is not None:return Complex(parts[0],-parts[1])
        return _wrap(_raw_unary(self._v,lambda v:v.conj()))

    conj = conjugate

    @property
    def real(self):
        if isinstance(self, Real):
            return self
        if self._parts[0] is None:
            value=Real._from_raw(_raw_unary(self._v,lambda v:v.re()),checked=True)
            self._parts=(value,self._parts[1])
        return self._parts[0]

    @property
    def imag(self):
        if isinstance(self, Real):
            return Real(0)
        if self._parts[1] is None:
            value=Real._from_raw(_raw_unary(self._v,lambda v:v.im()),checked=True)
            self._parts=(self._parts[0],value)
        return self._parts[1]

    @property
    def re(self):
        return self.real

    @property
    def im(self):
        return self.imag

    def sqrt(self):
        return sqrt(self)

    def __repr__(self):
        return repr(self._v)

    def __str__(self):
        return repr(self._v)

    def exact_data(self, bits=64):
        """JSON-safe exact defining polynomial/root index and rational rectangle.

        The indexed root uses FLINT's documented ``PolynomialRootIndexed``
        expression, not a numerical nearest-root guess. The extra rational
        rectangle can be independently checked after restoration.
        """
        if isinstance(self,Complex) and _known_parts(self) is not None:
            re,im=_known_parts(self)
            return {"schema":"exact-complex-components-v1","flint_version":"3.6.0",
                    "real_component":re.exact_data(bits),"imag_component":im.exact_data(bits),
                    "real_enclosure":[fraction_text(c) for c in re.interval(bits)],
                    "imag_enclosure":[fraction_text(c) for c in im.interval(bits)]}
        if is_deferred_raw(self._v):
            return {"schema":"selected-real-expression-DAG-scalar-v1",
                    "flint_version":"3.6.0","graph":self._v.to_data(),
                    "real_enclosure":[fraction_text(c) for c in self._v.rational_enclosure(bits)],
                    "imag_enclosure":["0","0"]}
        if isinstance(self._v,_backend.ca):
            expression=self._v.fexpr(serialize=True)
            return {"schema":"flint-calcium-selected-expression-v1",
                    "flint_version":"3.6.0","expression":_expression_data(expression),
                    "real_enclosure":[fraction_text(c) for c in self.real.interval(bits)],
                    "imag_enclosure":[fraction_text(c) for c in self.imag.interval(bits)]}
        expression = _qq(self._v).fexpr(formula=False, root_index=True)
        if str(expression.head()) != "PolynomialRootIndexed":
            raise ArithmeticError("Unexpected exact root representation")
        polynomial, index = expression.args()
        if str(polynomial.head()) != "List":
            raise ArithmeticError("Unexpected exact polynomial representation")
        coefficients = [str(c) for c in polynomial.args()]
        return {"schema": "flint-qqbar-selected-root-v1", "flint_version": "3.6.0",
                "polynomial_ascending": coefficients,
                "coefficient_encoding":"decimal_integer_strings",
                "root_index": _parse_integer(str(index)),
                "root_index_convention": "FLINT PolynomialRootIndexed",
                "real_enclosure": [fraction_text(c) for c in self.real.interval(bits)],
                "imag_enclosure": [fraction_text(c) for c in self.imag.interval(bits)]}


@total_ordering
class Real(_Arithmetic):
    """An exactly selected real algebraic number."""
    __slots__ = ("_v",)

    def __init__(self, value=0):
        if isinstance(value, Real):
            self._v=value._v
        elif isinstance(value, Complex):
            parts=_known_parts(value)
            if parts is not None:
                if not parts[1].is_zero():
                    raise ValueError("Cannot coerce a nonreal algebraic number to Real")
                self._v=parts[0]._v
            else:
                if not _is_real(value._v):
                    raise ValueError("Cannot coerce a nonreal algebraic number to Real")
                self._v = _R(value._v)
        else:
            self._v = _R(_rational(value))

    @classmethod
    def _from_raw(cls, value, checked=False):
        if not checked and not _is_real(value):
            raise ValueError("An exact real value was required")
        obj = object.__new__(cls)
        obj._v = _R(value)
        return obj

    def __lt__(self, other):
        return _raw_binary(self._v,Real(other)._v,lambda a,b:a<b)

    def sign(self):
        if is_deferred_raw(self._v):return self._v.sign()
        return 0 if self.is_zero() else (1 if _raw_binary(self._v,_R(0),lambda a,b:a>b) else -1)

    def floor(self):
        if is_deferred_raw(self._v):return self._v.floor()
        return _integer(_raw_unary(self._v,lambda v:v.floor()))

    def ceil(self):
        if is_deferred_raw(self._v):return self._v.ceil()
        return _integer(_raw_unary(self._v,lambda v:v.ceil()))

    def __floor__(self):
        return self.floor()

    def __ceil__(self):
        return self.ceil()

    def __int__(self):
        return self.floor() if self.sign() >= 0 else self.ceil()

    def nearest_integer(self, ties="even"):
        if ties not in ("even", "away", "toward_zero"):
            raise ValueError("ties must be even, away, or toward_zero")
        lower = self.floor()
        comparison = (self - Fraction(2 * lower + 1, 2)).sign()
        if comparison < 0:
            return lower
        if comparison > 0:
            return lower + 1
        if ties == "even":
            return lower if lower % 2 == 0 else lower + 1
        if ties == "away":
            return lower + 1 if self.sign() >= 0 else lower
        return lower if self.sign() >= 0 else lower + 1

    def as_fraction(self):
        if is_deferred_raw(self._v):return self._v.as_fraction()
        if isinstance(self._v,_backend.ca):
            try:
                # gr/ca.c returns DOMAIN only after a proved negative
                # ca_check_is_rational result; UNKNOWN is an exact fallback.
                rational=_backend.QQ(self._v)
            except _UNDECIDED:
                value=_qq(self._v)
                if not _backend.libflint.qqbar_is_rational(value._ref):
                    raise ValueError("The selected algebraic number is irrational")
                rational=_backend.QQ(value)
        else:
            value = self._v
            if not _backend.libflint.qqbar_is_rational(value._ref):
                raise ValueError("The selected algebraic number is irrational")
            rational = _backend.QQ(value)
        result = Fraction(_parse_integer(str(rational.numerator())),
                          _parse_integer(str(rational.denominator())))
        if not _raw_equal(self._v,_R(result)):
            raise ArithmeticError("Rational extraction failed its exact check")
        return result

    def interval(self, bits=53):
        if is_deferred_raw(self._v):return self._v.interval(bits)
        bits = int(bits)
        if bits < 0:
            raise ValueError("Interval precision must be nonnegative")
        scale = 1 << bits
        scaled = self * scale
        integer = scaled.floor()
        lower = Fraction(integer, scale)
        # Exact floor already proves lower <= self < lower + 2**(-bits).
        # Deciding equality with the lower endpoint is unnecessary and can
        # force an expensive algebraic-field canonicalization.
        return lower, Fraction(integer + 1, scale)

class Complex(_Arithmetic):
    """An exactly selected complex algebraic number."""
    __slots__ = ("_raw","_parts")

    @property
    def _v(self):
        # Section12 represents a complex number by its exact real coordinates.
        # Form a composite native field element only for an operation that
        # actually needs it, rather than merging both fields at every sum.
        if self._raw is None:
            real,imag=self._parts
            imaginary=_raw_binary(_C(_backend.QQbar.i()),_C(imag._v),lambda a,b:a*b)
            self._raw=_raw_binary(_C(real._v),imaginary,lambda a,b:a+b)
        return self._raw

    def __init__(self, real=0, imag=None):
        if imag is None:
            value = _coerce(real)
            if isinstance(value,Real):
                self._raw=None
                self._parts=(value,Real(0))
            else:
                self._raw=value._raw
                self._parts=value._parts
        else:
            real,imag=Real(real),Real(imag)
            self._raw=None
            self._parts=(real,imag)

    @classmethod
    def _from_raw(cls, value):
        obj = object.__new__(cls)
        obj._raw = _C(value)
        obj._parts=(None,None)
        return obj

    def as_fraction_pair(self):
        return self.real.as_fraction(), self.imag.as_fraction()

    def interval(self, bits=53):
        return self.real.interval(bits), self.imag.interval(bits)

    def __lt__(self,other):
        return Real(self) < Real(other)

    def __le__(self,other):
        return Real(self) <= Real(other)

    def __gt__(self,other):
        return Real(self) > Real(other)

    def __ge__(self,other):
        return Real(self) >= Real(other)

def _wrap(value,known_real=False):
    if is_deferred_raw(value):return Real._from_raw(value,checked=True)
    if known_real:
        return Real._from_raw(value,checked=True)
    # Calcium keeps complex results complex until a caller needs a real
    # coordinate. This prevents a gratuitous field decision after every sum.
    if isinstance(value,_backend.ca):
        return Complex._from_raw(value)
    return (Real._from_raw(value,checked=True) if _is_real(value)
            else Complex._from_raw(value))


def canonicalize(value):
    """Compact an exact expression to its selected algebraic minimal polynomial.

    The exact QQbar conversion preserves the value and selected embedding.
    Reinsertion in the active field is an algebraic representation change,
    with no numerical approximation or tolerance-dependent branch.
    """
    value=_coerce(value)
    if isinstance(value,Complex) and _known_parts(value) is not None:
        re,im=_known_parts(value)
        return Complex(canonicalize(re),canonicalize(im))
    return _wrap(_qq(value._v),known_real=isinstance(value,Real))


def sqrt(value):
    """Exact principal square root; positive on nonnegative real inputs."""
    value = _coerce(value)
    known_real=isinstance(value,Real) and value.sign()>=0
    return _wrap(_raw_sqrt(_C(value._v)),known_real=known_real)


def sqrt_nonnegative(value, *, identity):
    """Principal root under a named exact nonnegativity identity.

    This avoids re-proving a sum of squares or a unit-circle half-angle
    inequality only to classify its root as real. It does not change the value
    computed by the exact algebraic root constructor. The caller must establish
    the named nonnegativity precondition; arbitrary values should use ``sqrt``.
    """
    if not isinstance(identity,str) or not identity.strip():
        raise ValueError("A named exact identity establishing nonnegativity is required")
    value=real_from_identity(value,identity=identity)
    if is_deferred_raw(value._v):
        return Real._from_raw(value._v.sqrt_nonnegative(identity=identity),checked=True)
    return Real._from_raw(_raw_sqrt(_C(value._v)),checked=True)


def root(value, degree):
    """Exact principal ``degree``-th root, with positive root on positive reals."""
    degree = int(degree)
    if degree < 1:
        raise ValueError("Root degree must be positive")
    return _coerce(value) ** Fraction(1, degree)


def real_root(value, degree):
    """Signed real odd root, or the nonnegative real even root."""
    value = Real(value)
    degree = int(degree)
    if degree < 1:
        raise ValueError("Root degree must be positive")
    if value.sign() < 0:
        if degree % 2 == 0:
            raise ValueError("An even real root of a negative number is undefined")
        return -Real(root(-value, degree))
    return Real(root(value, degree))


def nearest_integer(value, ties="even"):
    return Real(value).nearest_integer(ties)


def sign(value):
    return Real(value).sign()


def is_zero(value):
    return _coerce(value).is_zero()


def real_from_identity(value, *, identity):
    """Preserve an algebraic value known real from a named exact source identity.

    This is a typing operation, not ``Re(value)`` and not a numerical projection.
    The caller is responsible for the stated algebraic precondition (for example
    the trace of an exact SU(2) matrix). Use ``Real(value)`` to *test* reality of
    an arbitrary value. Requiring a nonempty identity makes proof-dependent
    uses explicit in the source. The underlying exact scalar is unchanged.
    """
    if not isinstance(identity,str) or not identity.strip():
        raise ValueError("A named exact identity establishing reality is required")
    value=_coerce(value)
    if isinstance(value,Complex) and value._parts[0] is not None:
        # The named identity proves the imaginary coordinate is zero; reuse
        # the exact retained real coordinate without field projection.
        return value._parts[0]
    return Real._from_raw(value._v,checked=True)


def polynomial_value(coefficients, value):
    """Evaluate ascending coefficients by exact Horner arithmetic."""
    coefficients=[_coerce(c) for c in coefficients];value=_coerce(value)
    if any(is_deferred(item) for item in coefficients+[value]):
        result=Real(0)
        for coefficient in reversed(coefficients):result=result*value+coefficient
        return result
    domain=_backend.PolynomialRing(_CA) if _CA is not None else _P
    polynomial=domain([_C(c._v) for c in coefficients])
    try:
        result=polynomial(value._v)
    except _UNDECIDED:
        exact_polynomial=_P([_qq(c._v) for c in coefficients])
        result=exact_polynomial(_qq(value._v))
    return _wrap(result,known_real=isinstance(value,Real) and all(isinstance(c,Real) for c in coefficients))


def algebraic_roots(coefficients):
    """All complex roots with exact multiplicity, ordered lexicographically.

    Coefficients are in ascending order. FLINT isolates roots in the unlimited
    exact algebraic closure, preserving coefficient embeddings and multiplicity.
    """
    coefficients = [_coerce(c) for c in coefficients]
    while coefficients and coefficients[-1].is_zero():
        coefficients.pop()
    if not coefficients:
        raise ValueError("The zero polynomial has no finite root enumeration")
    if len(coefficients) == 1:
        return []
    polynomial = _P([_qq(c._v) for c in coefficients])
    values, multiplicities = polynomial.roots()
    roots = []
    for raw_value, multiplicity in zip(values, multiplicities):
        if not bool(polynomial(raw_value).is_zero()):
            raise ArithmeticError("Exact polynomial root substitution failed")
        value = _wrap(raw_value)
        roots.append((value, int(multiplicity)))
    if sum(m for _, m in roots) != len(coefficients) - 1:
        raise ArithmeticError("Exact root multiplicities do not sum to the degree")
    roots.sort(key=lambda pair: (pair[0].real, pair[0].imag))
    return roots


def real_roots(coefficients,*,progress=None,explicit_radical_roots=False):
    """Sorted distinct real roots and multiplicities of an algebraic polynomial."""
    coefficients = [_coerce(c) for c in coefficients]
    while coefficients and coefficients[-1].is_zero():
        coefficients.pop()
    if not coefficients:
        raise ValueError("The zero polynomial has no finite root enumeration")
    if len(coefficients) == 1:
        return []
    if explicit_radical_roots and all(isinstance(c,Real) for c in coefficients):
        from .exact_small_roots import small_real_roots
        direct=small_real_roots(coefficients)
        if direct is not None:
            if progress is not None:
                progress('explicit_small_polynomial_roots_completed',
                         {'degree':len(coefficients)-1,'distinct_roots':len(direct)})
            return direct
    raw_coefficients=[]
    for index,coefficient in enumerate(coefficients):
        if progress is not None:
            progress('coefficient_canonicalization_started',{'index':index,'count':len(coefficients)})
        raw_coefficients.append(_qq(coefficient._v))
        if progress is not None:
            progress('coefficient_canonicalization_completed',{'index':index,'count':len(coefficients)})
    if (all(_backend.libflint.qqbar_is_real(v._ref) for v in raw_coefficients)
            and any(not _backend.libflint.qqbar_is_rational(v._ref) for v in raw_coefficients)):
        from .exact_numberfield import shared_real_roots
        shared=shared_real_roots(coefficients,_original_raw=raw_coefficients,progress=progress)
        if shared is not None:return shared
    polynomial = _P(raw_coefficients)
    # Asking the exact real domain directly avoids ever constructing the real
    # and imaginary projections of unused high-degree complex roots.
    if progress is not None:progress('rational_polynomial_roots_started',{'degree':len(coefficients)-1})
    values, multiplicities = polynomial.roots(domain=_backend.AA)
    if progress is not None:progress('rational_polynomial_roots_completed',{'distinct_roots':len(values)})
    roots=[]
    for value,multiplicity in zip(values,multiplicities):
        if not bool(polynomial(_qq(value)).is_zero()):
            raise ArithmeticError("Exact real polynomial root substitution failed")
        roots.append((Real._from_raw(value,checked=True),int(multiplicity)))
    roots.sort(key=lambda pair: pair[0])
    return roots


def root_membership_witness(coefficients,value):
    """Retained original-embedding Sturm proof for a shared-field root, if any."""
    from .exact_numberfield import root_membership_witness as witness
    return witness(coefficients,value)


def is_polynomial_root(coefficients,value):
    """Prove membership by its retained exact Sturm certificate or substitution."""
    if root_membership_witness(coefficients,value) is not None:return True
    return polynomial_value(coefficients,value).is_zero()


def isolated_real_roots(coefficients, bits=53):
    """Return real roots with disjoint rational brackets and exact multiplicities.

    A single exact reciprocal-gap calculation gives sufficient precision for
    all brackets. This is a finite algebraic rule, not a root-separation guess.
    """
    roots = real_roots(coefficients)
    precision = max(0, int(bits))
    if len(roots) > 1:
        gap = min(roots[i + 1][0] - roots[i][0] for i in range(len(roots) - 1))
        if gap.sign() <= 0:
            raise ArithmeticError("Distinct exact roots were not strictly ordered")
        inverse_gap_ceiling = (1 / gap).ceil()
        precision = max(precision, inverse_gap_ceiling.bit_length() + 2)
    result = [(value, multiplicity, value.interval(precision))
              for value, multiplicity in roots]
    if any(result[i][2][1] >= result[i + 1][2][0]
           for i in range(len(result) - 1)):
        raise ArithmeticError("Exact gap-based root intervals are not disjoint")
    return result


def from_exact_data(data):
    """Restore a selected exact algebraic root and verify its saved rectangle."""
    if data.get('schema')=='selected-real-expression-DAG-scalar-v1':
        _load_deferred_types()
        if data.get('flint_version')!='3.6.0':raise ValueError('Unexpected exact DAG scalar version')
        value=Real._from_raw(_RealDAGContext.from_data(data['graph'],verify_premises=True),checked=True)
        lo,hi=map(_rational,data['real_enclosure'])
        if lo>hi or value<lo or value>hi:raise ValueError('Saved rectangle does not enclose the exact DAG scalar')
        if list(map(_rational,data.get('imag_enclosure',())))!=[Fraction(0),Fraction(0)]:
            raise ValueError('A saved exact-real DAG must have zero imaginary enclosure')
        return value
    if data.get("schema")=="exact-complex-components-v1":
        if data.get("flint_version")!="3.6.0":
            raise ValueError("Unexpected exact-component version")
        re=Real(from_exact_data(data["real_component"]))
        im=Real(from_exact_data(data["imag_component"]))
        value=Complex(re,im)
        for coordinate,key in ((re,"real_enclosure"),(im,"imag_enclosure")):
            lo,hi=map(_rational,data[key])
            if lo>hi or coordinate<lo or coordinate>hi:
                raise ValueError("Saved rational rectangle does not enclose exact components")
        return value
    if data.get("schema")=="flint-calcium-selected-expression-v1":
        if data.get("flint_version")!="3.6.0":
            raise ValueError("Unexpected exact-expression version")
        expression=_restore_expression(data["expression"])
        value=_wrap(_backend.QQbar(expression))
        for coordinate,key in ((value.real,"real_enclosure"),(value.imag,"imag_enclosure")):
            lo,hi=map(_rational,data[key])
            if lo>hi or coordinate<lo or coordinate>hi:
                raise ValueError("Saved rational rectangle does not enclose the selected value")
        return value
    if data.get("schema") != "flint-qqbar-selected-root-v1":
        raise ValueError("Unknown selected-root encoding")
    if data.get("flint_version") != "3.6.0":
        raise ValueError("Unexpected selected-root ordering version")
    encoded_coefficients = data.get("polynomial_ascending")
    if (not isinstance(encoded_coefficients, list) or len(encoded_coefficients) < 2
            or any(type(c) not in (int,str) for c in encoded_coefficients)):
        raise ValueError("A nonconstant exact integer polynomial is required")
    coefficients=[c if type(c) is int else _parse_integer(c) for c in encoded_coefficients]
    if coefficients[-1]==0:
        raise ValueError("The defining polynomial must have a nonzero leading coefficient")
    index = data.get("root_index")
    if type(index) is not int or not 1 <= index < len(coefficients):
        raise ValueError("Root index is outside the polynomial degree")
    expression = _backend.fexpr("PolynomialRootIndexed")(
        _backend.fexpr("List")(*[_backend.fexpr(_domain_integer(_backend.ZZ,c)) for c in coefficients]), index)
    value = _wrap(_backend.QQbar(expression))
    if not polynomial_value(coefficients, value).is_zero():
        raise ArithmeticError("Restored algebraic value fails its defining equation")
    for coordinate, key in ((value.real, "real_enclosure"),
                            (value.imag, "imag_enclosure")):
        lo, hi = map(_rational, data[key])
        if lo > hi or coordinate < lo or coordinate > hi:
            raise ValueError("Saved rational rectangle does not enclose the selected root")
    return value


def _load_deferred_types():
    if not _DEFERRED_TYPES:
        # This lazy import also permits exact_dag_scalar to be the first
        # module imported in a fresh process. The DAG module registers its
        # completed class definitions below, after importing this module.
        from . import exact_dag_scalar


def defer_real(value,*,context=None):
    """Retain the exact algebraic expression at an explicit evaluation boundary."""
    _load_deferred_types()
    value=Real(value)
    if context is None and is_deferred_raw(value._v):return value
    context=_RealDAGContext() if context is None else context
    if not isinstance(context,_RealDAGContext):raise TypeError('Expected an exact real DAG context')
    return Real._from_raw(context.from_raw_real(value._v,
        real_identity='Existing exact Real scalar at a deliberate source evaluation boundary'),checked=True)


def is_deferred(value):
    if isinstance(value,Real):return is_deferred_raw(value._v)
    if isinstance(value,Complex):
        if value._raw is not None and is_deferred_raw(value._raw):return True
        parts=_known_parts(value)
        return parts is not None and any(is_deferred_raw(part._v) for part in parts)
    return is_deferred_raw(value)


def backend_info():
    return {"backend": "FLINT "+_ENGINE+" via official v3.6.0 ctypes binding",
            "python_flint_version": flint.__version__ if flint is not None else None,
            "library_source": _backend._library_source,
            "flint_version": _backend._flint_version,
            "qqbar_abi_bytes": _ctypes.sizeof(_backend.qqbar_struct),
            "arithmetic_engine": _ENGINE,
            "calcium_square_root": "exact ca_sqrt_inert" if _CA is not None else None,
            "calcium_initial_options": _CA.options() if _CA is not None else None,
            "limits_scope": "QQbar fallback is unlimited; Calcium heuristic limits only trigger exact fallback",
            "undecided_predicate_policy": "exact unlimited QQbar fallback",
            "degree_limit": -1, "coefficient_bit_limit": -1,
            "comparisons": "exact", "enclosures": "exact dyadic floor",
            "floating_point_inputs_accepted": False}


ZERO = Real(0)
ONE = Real(1)
I = Complex(0, 1)

