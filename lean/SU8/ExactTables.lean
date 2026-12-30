import SU8.FourthAnchor
import SU8.IntegralProjections

/-! Coefficient tables for the selection polynomial. The only input coordinates are
the common denominator and the real and imaginary numerators of the
proxy. Both interpolation and sign recovery use these coordinates. -/
open Polynomial SU8.ProxySymbols SU8.ProxyResidue SU8.ProxyProgram
open SU8.IntegralProjections SU8.AnchorEquations SU8.CoreEquations
open SU8.PolynomialProgram SU8.ReducedTransfer SU8.GridInterpolant
open SU8.Reply SU8.PaperTests SU8.IntegralTransfer SU8.Residue
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1100

abbrev Vector := Index → ℤ
def applyAt (x : Vector) : A →+* ℤ := MvPolynomial.eval x
def input (x : Vector) (f : A[X]) := f.map (applyAt x)

def program : Plan where
  num i := eval (i:A) (main*FourthForm.pair)
  den i := eval (i:A) (product^8*difference^2)
  polars := core (ProxySymbols.raw vars)

def tables (x : Vector) : Source :=
  ⟨input x main,input x FourthForm.pair,1,input x product,input x difference⟩

def profile (x : Vector) := program.polars.change (applyAt x)
def equations (x : Vector) := data program x
def source (p : ℕ) (R : Input) := tables (vector p R)

attribute [local irreducible] main product difference linear leading FourthForm.pair
attribute [local irreducible] vars

theorem samples (x : Vector) : At program (tables x) x := by
  constructor <;> funext i
  · change applyAt x (eval (i:A) (main*FourthForm.pair)) = _
    rw [SourceForms.node,Polynomial.map_mul,N,Source.num,tables,mul_one]
    rfl
  · change applyAt x (eval (i:A) (product^8*difference^2)) = _
    rw [SourceForms.node,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow]
    rfl

structure Line (x : Vector) : Prop where
  point : ∃ d : K, d ≠ 0 ∧ modP.comp (applyAt x) = atResidue d

variable {x : Vector} {p : ℕ} {R : Input} {U : Proxy.M 7}

theorem line (hu : FixedProxy.certified U) (h : ‖asMatrix R - U‖ ≤ 1/2^(p+37)) :
    Line (vector p R) := ⟨evaluation hu h⟩

theorem Line.map (h : Line x) {f : A[X]} {g : K[X]}
    (hf : ∀ {d : K}, d ≠ 0 → f.map (atResidue d) = g) :
    (input x f).map modP = g := by
  obtain ⟨d,hd,e⟩ := h.point
  rw [input,map_map,e,hf hd]

theorem Line.agrees (h : Line x) : Agrees (tables x) := by
  constructor
  · exact h.map main_map
  · simp only [tables,mul_one]
    exact h.map FourthForm.pair_map
  · exact h.map product_map
  · exact h.map difference_map
  · exact natDegree_map_le.trans main_degree
  · simp only [tables,mul_one]
    exact natDegree_map_le.trans FourthForm.pair_degree
  · exact natDegree_map_le.trans product_degree
  · exact natDegree_map_le.trans difference_degree

theorem agrees (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Agrees (source p R) := (line hu h).agrees

end SU8.ExactTables
