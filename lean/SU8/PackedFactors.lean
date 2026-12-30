import SU8.PackedCubic

open Matrix SU8.PackedLane SU8.ResidueData SU8.CubicRing
open SU8.SpinChart SU8.PolarPolynomial SU8.PackedCubic
noncomputable section
namespace SU8.PackedFactors
set_option maxRecDepth 55000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 1100

def det3 {A : Type} [CommRing A] (X : M 3 A) :=
  X 0 0*(X 1 1*X 2 2-X 1 2*X 2 1) -
  X 0 1*(X 1 0*X 2 2-X 1 2*X 2 0) +
  X 0 2*(X 1 0*X 2 1-X 1 1*X 2 0)

theorem det3_eq {A : Type} [CommRing A] (X : M 3 A) : det3 X = X.det := by
  rw [det3,Matrix.det_fin_three];ring

def fastNorm (v : R) : D := det3 (table v)
theorem fastNorm_eq (v : R) : fastNorm v = CubicRing.norm v := det3_eq _

def avg (x y : R) := (505:R)*(x+y)
def q := avg left.q right.q
def d := avg left.d right.d
def x (O : Signals SU8.Residue.K) :=
  let U := change includeK O
  normSq (direction (tx U) (tz U) z c)
def x₂ := avg (x plus) (x minus)

theorem checkQ : b₃^4 * fastNorm q = word Q (by decide) := by
  apply PackedLane.Word.ext
  decide +kernel
theorem checkE : b₃^4 * fastNorm d = word E (by decide) := by
  apply PackedLane.Word.ext
  decide +kernel
theorem checkX : b₃^2 * fastNorm x₂ = word X2 (by decide) := by
  apply PackedLane.Word.ext
  decide +kernel

end SU8.PackedFactors
