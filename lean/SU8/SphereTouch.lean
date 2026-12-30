import SU8.SphereMotion
import Mathlib.Analysis.Complex.RealDeriv

/-! The coordinate velocity is tangent to the sphere. This
identity implies the trace cancellation for each local generator. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
theorem tangent_perp (p : ℕ) (x : Sphere d) (t : ℝ) :
    ∑ i, (route p x t).val i * tangent p x t i = 0 := by
  have h := HasDerivAt.sum (u:=Finset.univ)
    (fun i _ => (route_der p x t i).pow 2)
  have e : (fun s => ∑ i, (route p x s).val i ^ 2) = fun _ => (1:ℝ) :=
    funext fun s => (route p x s).property
  rw [e] at h
  have b := h.unique (hasDerivAt_const _ _)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc,← Finset.mul_sum] at b
  exact (mul_eq_zero.mp b).resolve_left (by norm_num)

theorem complex_der {a b : ℝ → ℝ} {x y t : ℝ} (ha : HasDerivAt a x t) (hb : HasDerivAt b y t) :
    HasDerivAt (fun s => (⟨a s,b s⟩:ℂ)) (⟨x,y⟩:ℂ) t := by
  have e (z w : ℝ) : (z:ℂ) + (w:ℂ)*Complex.I = ⟨z,w⟩ := by apply Complex.ext <;> simp
  simpa only [e] using ha.ofReal_comp.add (hb.ofReal_comp.mul_const Complex.I)

def flag (b : Bool) : ℂ := if b then -1 else 1

theorem flag_product (b c : Bool) : flag (b ^^ c) = flag b * flag c := by
  cases b <;> cases c <;> simp [flag]

end SU8.Rounding
