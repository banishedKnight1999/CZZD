import SU8.PackedFactors
open SU8.PackedFactors SU8.Radical

open Matrix SU8.PackedLane SU8.ResidueData SU8.CubicRing
open SU8.SpinChart SU8.PolarPolynomial SU8.PackedCubic
noncomputable section
namespace SU8.PackedMarker
set_option maxRecDepth 55000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 1100

section MatrixCalculation
variable {R : Type} [CommRing R]

def fastScore (X Y : M 3 R) :=
  let D := Y*X-X*Y
  det3 (D+Dᵀ)

def fastReduced (W : R) (U V : Family R) (A B : M 4 R) :=
  fastScore (wedge U V A A + W • wedge U V B B)
    (wedge U V A B + wedge U V B A)

def fastMarker (W q : R) (U V : Family R) (A B L J : M 4 R) : Pair q :=
  fastReduced (base q W) (family (base q) U) (family (base q) V)
    (affine q L A) (affine q J B)

def fastTerms (W : R) (U V : Family R) (o : Split R) : Terms R :=
  let D := gram₀ W o.k₀ o.k₁
  let E := gram₁ o.k₀ o.k₁
  let s := sumPair D
  let q := productPair W D E
  let L := polar₀ W s o.k₀ o.k₁ D E
  let J := polar₁ s o.k₀ o.k₁ D E
  let p := fastMarker W q U V o.k₀ o.k₁ L J
  ⟨cubic W o.h₀ o.h₁,q,disc s q,p.a,p.b⟩

theorem fastTerms_eq (W : R) (U V : Family R) (o : Split R) :
    fastTerms W U V o = terms W U V o := by
  simp only [fastTerms,terms,fastMarker,marker,fastReduced,reduced,fastScore,score,det3_eq]

def fastSystem (z c i : R) (O : Signals R) : Terms R :=
  fastTerms (square z) (generators i) (generators (-i))
    (split z (combine O (direction (tx O) (tz O) z c)))

theorem fastSystem_eq (z c i : R) (O : Signals R) :
    fastSystem z c i O = system z c i O := by rw [fastSystem,fastTerms_eq];rfl

end MatrixCalculation

def positive := fastSystem z c 469 (SpinChart.change includeK plus)
def negative := fastSystem z c (-469) (SpinChart.change includeK minus)
def a := avg positive.p₀ negative.p₀
def b := avg positive.p₁ negative.p₁
def squareMarker := a^2-q*b^2

end SU8.PackedMarker
