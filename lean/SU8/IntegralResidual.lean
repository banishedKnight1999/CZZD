import SU8.RecoverySign
import SU8.IntegralTest

/-! Base change for the recovered sign. Form the squared equation
and the adjugate over the integers, keeping all denominators cleared. -/
open Polynomial Finset SU8.CubicColumns SU8.RootFamily
noncomputable section
namespace SU8.IntegralResidual
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

structure Data (R : Type) [CommRing R] where
  b : ℕ → R[X]
  p₀ : ℕ → R[X]
  p₁ : ℕ → R[X]
  q : ℕ → R[X]

variable {R S : Type} [CommRing R] [CommRing S]
def Data.change (a : Data R) (φ : R →+* S) : Data S :=
  ⟨Polynomial.map φ ∘ a.b,Polynomial.map φ ∘ a.p₀,Polynomial.map φ ∘ a.p₁,Polynomial.map φ ∘ a.q⟩

def pack (d : ℕ) (f : ℕ → R[X]) : (R[X])[X] := ∑ i ∈ range (d+1), C (f i) * X^i
def marker (a : Data R) := pack 36 a.p₀ ^ 2 - pack 4 a.q * pack 34 a.p₁ ^ 2
def entry (a : Data R) (i : Fin 3) := (tailBlock 72 a.b (marker a).coeff).adjugate 2 i
def form (d : ℕ) (f : ℕ → R[X]) (A B : R[X]) :=
  ∑ i ∈ range (d+1), f i * A^i * B^(d-i)
def signPoly (a : Data R) :=
  -form 36 a.p₀ (entry a 1) (entry a 0) * form 34 a.p₁ (entry a 1) (entry a 0)

variable (φ : R →+* S) (a : Data R)

theorem change_pack (d : ℕ) (f : ℕ → R[X]) :
    (pack d f).map (Polynomial.mapRingHom φ) = pack d (Polynomial.map φ ∘ f) := by
  simp only [pack,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,Polynomial.map_X,Function.comp_apply]
  rfl

theorem change_marker :
    (marker a).map (Polynomial.mapRingHom φ) = marker (a.change φ) := by
  rw [marker,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_pow,
    change_pack,change_pack,change_pack]
  rfl

theorem change_entry (i : Fin 3) : (entry a i).map φ = entry (a.change φ) i := by
  let ψ := Polynomial.mapRingHom φ
  have e : ψ ∘ (marker a).coeff = (marker (a.change φ)).coeff := by
    rw [← change_marker]
    funext k
    rw [coeff_map];rfl
  change (ψ.mapMatrix (tailBlock 72 a.b (marker a).coeff).adjugate) 2 i = _
  rw [RingHom.map_adjugate,map_tail,e]
  rfl

theorem change_form (d : ℕ) (f : ℕ → R[X]) (A B : R[X]) :
    (form d f A B).map φ = form d (Polynomial.map φ ∘ f) (A.map φ) (B.map φ) := by
  simp only [form,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,Function.comp_apply]

theorem change_sign : (signPoly a).map φ = signPoly (a.change φ) := by
  rw [signPoly,Polynomial.map_mul,Polynomial.map_neg,change_form,change_form,change_entry,change_entry]
  rfl

def real (r : Data ℤ) : PaperTests.Equations :=
  let d := r.change (Int.castRingHom ℝ)
  ⟨d.b,d.p₀,d.p₁,d.q⟩

theorem sign_eq (r : Data ℤ) (z : ℝ) :
    value (signPoly r) z = (PaperTests.residual (real r)).eval z := by
  rw [value,← eval_map,change_sign]
  rfl

end SU8.IntegralResidual
