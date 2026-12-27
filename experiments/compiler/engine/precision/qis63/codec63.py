"""Standalone integer checker for QIS63 v1, Python 3.10+ standard library only.

A verified statement binds a packet to a separately supplied target, tolerance
and oracle radius. SHA-256 is a corruption check, not an authentication scheme.
A positive radius is an external premise about the true SU(8) target.
The verifier applies the emitted gates to the eight basis vectors in order.
It does not trust compiler metadata, polynomial witnesses or timings.
"""
import argparse
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from hashlib import sha256
from hmac import compare_digest
import json
from math import gcd, isqrt
from pathlib import Path
import re
import sys


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _integer(x):
    if type(x) is int:
        return x
    _require(type(x) is str and re.fullmatch(r"0|-?[1-9][0-9]*", x),
             "Expected an integer or a canonical decimal integer string")
    # Decimal converts large exact integers without changing Python's digit cap.
    return int(Decimal(x))


def _ratio(x):
    if type(x) is int or isinstance(x, Fraction):
        return Fraction(x)
    if type(x) is str:
        if x.count("/") == 1:
            a, b = map(_integer, x.split("/"))
            _require(b != 0, "Zero rational denominator")
            return Fraction(a, b)
        _require(re.fullmatch(r"[+-]?(?:[0-9]+\.?[0-9]*|\.[0-9]+)(?:[eE][+-]?[0-9]+)?", x),
                 "Malformed decimal tolerance or radius")
        try:
            x = Decimal(x)
        except InvalidOperation as error:
            raise ValueError("Invalid decimal tolerance or radius") from error
    _require(isinstance(x, Decimal) and x.is_finite(),
             "Use exact rational values for tolerance and radius")
    return Fraction(x)


def _text(r):
    n = format(Decimal(r.numerator), "f")
    return n if r.denominator == 1 else n + "/" + format(Decimal(r.denominator), "f")


def _frame(blob):
    _require(isinstance(blob, (bytes, bytearray)) and blob[:6] == b"QIS63\x01",
             "Expected a QIS63 v1 packet")
    # Bound the precision by the data already present, before shifts by p.
    p = 0
    at = 6
    while True:
        _require(at < len(blob) - 32, "Missing or unterminated precision")
        octet = blob[at]
        p |= (octet & 127) << (7 * (at - 6))
        _require(p <= len(blob), "Impossible packet precision")
        at += 1
        if octet < 128:
            _require(octet != 0, "Zero or noncanonical precision")
            break
        _require(7 * (at - 6) < len(blob).bit_length(), "Overlong precision")
    width = p + 9
    size = 63 * width + 1
    length = (size + 7) // 8
    _require(len(blob) == at + length + 32, "Packet length does not match precision")
    _require(compare_digest(sha256(blob[:-32]).digest(), blob[-32:]),
             "Packet digest mismatch")
    bits = int.from_bytes(blob[at:-32], "big")
    _require(bits.bit_length() <= size, "Nonzero padding")
    fields = []
    half = 1 << (width - 1)
    mask = 2 * half - 1
    for _ in range(63):
        # Extract least significant fields first, interpreting two's complement.
        fields.append(((bits & mask) ^ half) - half)
        bits >>= width
    fields.reverse()
    return p, length, 1 - 2 * bits, fields


from fractions import Fraction as F
need=_require
def leb(p):
    need(type(p) is int and p>=1,'positive integer precision')
    out=bytearray()
    while p>=128:
        out.append(128|(p&127));p>>=7
    out.append(p)
    return bytes(out)
def size(p):return 38+len(leb(p))+(1+63*(p+9)+7)//8
def pack(p,sign,t):
    header=b'QIS63\x01'+leb(p)
    need(len(t)==63 and type(sign) is int and sign in (-1,1),'field count/sign')
    w=p+9;n=1<<(w-1);a=int(sign<0)
    for v in t:
        need(type(v) is int and -n<v<n,'field out of range')
        a=(a<<w)|(v&((n<<1)-1))
    b=header+a.to_bytes((1+63*w+7)//8,'big')
    return b+sha256(b).digest()
def read_frame(b):
    p,_,sg,t=_frame(b)
    need(min(t)>-(1<<(p+8)),'reserved field')
    return p,sg,t
def schedule():
    e=42
    for j in range(9):
        if j:
            for m in (6,5,3):
                if (j,m) in ((3,5),(7,6)):continue
                if (j,m)==(6,6):yield j,m,None,'C'
                else:
                    yield j,m,e,'P';e+=1
        if j==0:yield j,4,0,'XYZ'
        if j in (3,5):yield j,4,None,'G'
        if j==8:
            yield j,4,3,'Z'
            yield j,4,4,'Y'
        yield j,2,5+2*j,('XY' if j<8 else 'XYZ')
        yield j,1,(24,26,28,30,32,34,37,38,39)[j],('XY' if j<5 else 'Y' if j in (6,7) else 'XYZ')
    need(e==63,'edge count')

def pad(v,kind):
    if kind=='Y':return (v[0],0,v[1],0)
    if kind=='Z':return (v[0],0,0,v[1])
    if kind=='XY':return (*v,0)
    return tuple(v)

def factors(p,sg,t,deriv=False):
    n=(1<<(p+8))-1
    for layer,m,k,kind in schedule():
        if kind=='C':
            yield layer,m,k,(),1,[];continue
        if kind=='G':
            yield layer,m,k,(1,-1,-1,1),2,[];continue
        u=t[k:k+len(kind)];a=sg if k==0 else 1
        h=sum(x*x for x in u);d=n*n+h
        v=[a*(n*n-h)]+[a*2*n*x for x in u];dv=[]
        if deriv:
            for j,x in enumerate(u):
                z=[-2*a*n*x]+[2*a*n*n*int(i==j) for i in range(len(u))]
                dv.append(pad([r*d-2*n*x*b for r,b in zip(z,v)],kind))
        need(sum(x*x for x in v)==d*d,'non-unit sphere')
        yield layer,m,k,pad(v,kind),d,dv

def identity(scale=1):
    return [[(scale*int(i==j),0)for i in range(8)]for j in range(8)]

def decode(blob):
    p,sg,t=read_frame(blob)
    return dict(p=p,sign=sg,payload_bytes=(63*(p+9)+8)//8,packet_bytes=len(blob),A_count=8,
             operations=[(m,v,d)for _,m,_,v,d,_ in factors(p,sg,t)])


def _mul(a, b):
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def _add(a, b):
    return a[0] + b[0], a[1] + b[1]


def reconstruct(decoded):
    """Return the eight columns as Gaussian integer pairs and a common divisor."""
    columns = [[(int(i == j), 0) for i in range(8)] for j in range(8)]
    divisor = 1
    for mask, nums, d in decoded["operations"]:
        if not nums:
            for col in columns:
                for i in (2,3,6,7):
                    a,b=col[i]
                    col[i]=(-b,a) if i&4 else (b,-a)
        elif len(nums) == 2:
            c, s = nums
            for i in range(8):
                phase = (c, -s if (i & mask).bit_count() == 1 else s)
                for col in columns:
                    col[i] = _mul(phase, col[i])
        else:
            w, x, y, z = nums
            for i in range(8):
                if i & mask:
                    continue
                for col in columns:
                    lo, hi = col[i], col[i | mask]
                    col[i] = _add(_mul((w, z), lo), _mul((y, x), hi))
                    col[i | mask] = _add(_mul((-y, x), lo), _mul((w, -z), hi))
        divisor *= d
    return columns, divisor


def _target(target):
    _require(isinstance(target, dict) and
             {"real_numerators", "imag_numerators", "denominator"} <= target.keys(),
             "Expected an 8 by 8 rational target")
    re, im = target["real_numerators"], target["imag_numerators"]
    for m in (re, im):
        _require(isinstance(m, (tuple, list)) and len(m) == 8 and
                 all(isinstance(row, (tuple, list)) and len(row) == 8 for row in m),
                 "Expected an 8 by 8 rational target")
    d = _integer(target["denominator"])
    _require(d > 0, "Expected a positive target denominator")
    return [[(_integer(re[i][j]), _integer(im[i][j])) for i in range(8)]
            for j in range(8)], d


def _su8(cols, d):
    for j, col in enumerate(cols):
        for i in range(j + 1):
            dot = (0, 0)
            for (x, y), z in zip(cols[i], col):
                dot = _add(dot, _mul((x, -y), z))
            _require(dot == (d * d * (i == j), 0), "Zero-radius target is not unitary")
    # Laplace expansion of every leading-row minor, indexed by its column
    # subset. There are 256 states and no division or numerical pivots.
    minors = [(1, 0)]
    for mask in range(1, 256):
        row = mask.bit_count() - 1
        acc = (0, 0)
        sub = mask
        while sub:
            col = sub.bit_length() - 1
            term = _mul(cols[col][row], minors[mask ^ (1 << col)])
            if (mask >> (col + 1)).bit_count() & 1:
                term = -term[0], -term[1]
            acc = _add(acc, term)
            sub ^= 1 << col
        minors.append(acc)
    _require(minors[-1] == (d ** 8, 0), "Zero-radius target determinant differs from one")


def _grid(cols, d, size):
    # Fraction.__round__ is nearest with even ties, including negatives.
    return [[tuple(round(Fraction(size * v, d)) for v in z) for z in col] for col in cols]


def _square(a, ad, b, bd):
    return sum((x * bd - y * ad) ** 2 for ac, bc in zip(a, b)
               for az, bz in zip(ac, bc) for x, y in zip(az, bz))


def verify(blob, target, epsilon, radius=0):
    """Raise ValueError on rejected requests. Return exact, JSON-safe evidence."""
    eps, rad = _ratio(epsilon), _ratio(radius)
    _require(0 < eps < 1, "Expected epsilon strictly between zero and one")
    decoded = decode(blob)
    p = decoded["p"]
    eta = Fraction(1, 1 << p)
    _require(eta <= eps < 2 * eta, "Precision differs from requested accuracy")
    _require(0 <= rad <= eta / (1 << 37), "Invalid oracle radius")
    cols, d = _target(target)
    if not rad:
        _su8(cols, d)
    size = 1 << (p + 44)
    grid = _grid(cols, d, size)
    _require(_square(cols, d, grid, size) <= (12 * d) ** 2, "Grid rounding failed")
    # Every decoded quaternion is SU(2) by its sphere identity. Each circle
    # action has four copies of a phase and four of its conjugate.
    w, den = reconstruct(decoded)
    residual = _square(w, den, grid, size)
    # s0 = 2^(p+17), S0/s0 = 2^27 in (10.5). Compute the exact ceiling.
    unit = den << 27
    steps = isqrt(residual) // unit
    if (steps * unit) ** 2 < residual:
        steps += 1
    b = Fraction((steps << 27) + 140, size)
    budget = 3 * eta / 4
    _require(b <= budget < eps, "Canonical-grid certificate exceeds the requested budget")
    available = budget - rad
    _require(_square(w, den, cols, d) * available.denominator ** 2 <=
             (available.numerator * d * den) ** 2,
             "Direct target comparison exceeds the requested budget")
    return {"passed": True, "format": "su8-qis63-v1", "p": p,
            "tolerance": _text(eps), "input_error": _text(rad),
            "bound": _text(b), "budget": _text(budget),
            "certificate": "Frobenius (10.5), integer ceiling",
            "external_enclosure": bool(rad), "exact_target_checked": not rad,
            "A_count": decoded["A_count"], "packet_bytes": len(blob),
            "payload_bytes": decoded["payload_bytes"],
            "basis_columns": 8, "matrix_denominator_bits": den.bit_length(),
            "exact_gate_norms": True, "direct_target_checked": True,
            "packet_sha256": sha256(blob).hexdigest()}


def _read(path):
    def unique(pairs):
        obj = dict(pairs)
        _require(len(obj) == len(pairs), "Repeated JSON key")
        return obj
    return json.loads(path.read_text(encoding="utf-8"), parse_int=_integer,
                      object_pairs_hook=unique)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("target", type=Path)
    ap.add_argument("packet", type=Path)
    ap.add_argument("--epsilon", required=True)
    ap.add_argument("--input-error", default="0")
    args = ap.parse_args()
    try:
        result = verify(args.packet.read_bytes(), _read(args.target),
                        args.epsilon, args.input_error)
    except (ValueError, ArithmeticError, OSError, InvalidOperation) as exc:
        print(json.dumps({"passed": False, "error": str(exc)}))
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())

