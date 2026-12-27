"""Compute the separation shown in Figure 3(b) from archived root intervals."""
from fractions import Fraction as F
from pathlib import Path
import json, math

data=json.loads(Path(__file__).with_name("intervals.json").read_text())
assert (data["tag"], data["p"], data["degree"]) == (511,27,294)

def interval(name):
    return tuple(F(int(x,16),int(y,16)) for x,y in data[name])

a,b=interval("negative")
c,d=interval("positive")
assert a < b < c < d
assert float(a)==float(b)==float(c)==float(d)
spacing=F.from_float(math.ulp(float(a)))
assert spacing == F(1,2**45)
lower,upper=(c-b)/spacing,(d-a)/spacing
assert F("0.01053") < lower <= upper < F("0.01054")
print("Figure 3(b), target 511, p=27. Gap rounds to 0.0105 ulp.")
