"""Recompute the samples from the archived target 511 and check the reference data.

Source: target 511 at p=27. Work file psi contains an integer vector enclosing
the scaled degree-294 projection, in ascending powers of z. Each coefficient
may differ from the stored integer by between -1 and +2 (strict294.py).
The polar signs belong to the two verified lifts; they are not polynomial signs.
"""
import json, math, hashlib, sys
from pathlib import Path
from decimal import Decimal as D, localcontext
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent


def dec(x):
    return D(x.numerator) / D(x.denominator)


def interval(witness):
    return tuple(F(int(a, 16), int(b, 16)) for a, b in witness["z_interval"])


def regenerate(source):
    path = [source / side / "511_27.json" for side in ("work", "verified")]
    work, verified = [json.loads(p.read_text()) for p in path]
    poly = [int(a, 16) for a in work["psi"]]
    s = verified["summary"]
    assert (s["tag"], s["p"], s["degree"]) == (511, 27, 294)
    assert s["first_positive"] and s["positive_polar"] and s["success"]
    assert len(poly) == 295 and len(verified["negative_witnesses"]) == 1
    a, b = interval(verified["negative_witnesses"][0])
    c, d = interval(verified["axis_witness"])
    assert a < b < c < d
    assert float(a) == float(b) == float(c) == float(d)
    f = F.from_float(float(a))
    ulp = F.from_float(math.ulp(float(a)))
    assert ulp == F(1, 2**45)
    assert max(b - a, d - c) < F(1, 10**163)
    xm, xp = [((l+h)/2-f)/ulp for l,h in [(a,b),(c,d)]]
    lo, hi = F(-2145,10000), F(-1985,10000)
    # 241 uniformly spaced locations and logarithmic refinement at each
    # steep crossing. This retains the asinh ordinate of the source graph
    # without drawing a diagonal segment across a nearly vertical crossing.
    offsets = {lo+(hi-lo)*i/240 for i in range(241)}
    for root in (xm, xp):
        offsets.add(root)
        for i in range(5, 34):
            for j in (1, -1):
                offsets.add(root + j*F(1, 2**i*100))
    zs = sorted(offsets)
    assert all(abs(f+ulp*x) < 134 for x in zs)

    # As in the original inset, evaluate the saved representative by Horner.
    # Evaluate twice, with more precision than needed at the plotted scale.
    def evaluate(prec):
        with localcontext() as ctx:
            ctx.prec = prec
            coef = [D(k) for k in poly[::-1]]
            def horner(z):
                v = coef[0]
                for k in coef[1:]:
                    v = v*z+k
                return v
            median = horner(dec(f+ulp*(xm+xp)/2))
            # A relative scale, independent of the coefficient normalization.
            ref = abs(median) / D(10**9)
            assert ref > D("1e1275")
            # Absolute uncertainty of the stored coefficients, uniform on
            # this chart, is <= 2*295*134^294. Even the extra 1e9 rescaling
            # cannot affect the plotted ordinates.
            assert D(2*295*134**294) / ref < D('1e-640')
            vals = [horner(dec(f+ulp*x))/ref for x in zs]
            for x, value in zip(zs, vals):
                if x in (xm, xp):
                    assert abs(value) < D('1e-120')
                else:
                    assert (value < 0) == (xm < x < xp)
                    assert abs(value) > D("1e-12")
            return [[float(x),float(v)] for x,v in zip(zs,vals)]
    pairs = evaluate(1480)
    assert pairs == evaluate(1850)
    assert abs(float((c-b)/ulp)-0.010530281426948396) < 1e-16
    assert abs(float((d-a)/ulp)-0.010530281426948396) < 1e-16
    output = dict(
        target=511, p=27, degree=294, work_bits=work["prec"],
        sha256={p.parent.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in path},
        binary64=float(f).hex(), ulp=float(ulp).hex(),
        x="(z - nearest binary64 value) / ulp",
        x_negative_lift=float(xm), x_positive_lift=float(xp),
        gap_bounds=[format(dec(t),'.22E') for t in [c-b,d-a]],
        ref="A = 10^(-9) |S((z_minus + z_plus)/2)|",
        samples="pairs of [x, S(z)/A] for the saved coefficient vector",
        data=pairs)
    assert output == json.loads((HERE/"rootpair.json").read_text()), "Root pair samples differ from the archive"
    print(float(f), float(xm), float(xp), float(xp-xm), len(pairs))
    print("range",min(math.asinh(v) for z,v in pairs),max(math.asinh(v) for z,v in pairs))

if __name__ == "__main__":
    regenerate(Path(sys.argv[1]) if len(sys.argv)>1 else HERE / "target511")
