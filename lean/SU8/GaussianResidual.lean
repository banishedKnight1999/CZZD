import SU8.GridCover
import SU8.ResidualGuard
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Test a dyadic complex point by a single comparison of integer
squares. The scale clears all denominators before evaluation. -/
open Polynomial SU8.IsolationDisk
noncomputable section
namespace SU8.RootIsolation
set_option maxHeartbeats 1050000

abbrev G := GaussianInt
abbrev toC := GaussianInt.toComplex

def point (κ : ℕ) (x : G) := toC x / (2:ℂ)^κ

theorem re (κ : ℕ) (x : G) : (point κ x).re = (x.re:ℝ)/2^κ := by
  have e : (2:ℂ)^κ = ((2^κ:ℝ):ℂ) := by push_cast;rfl
  rw [point,e,Complex.div_ofReal_re,GaussianInt.to_real_re]

theorem im (κ : ℕ) (x : G) : (point κ x).im = (x.im:ℝ)/2^κ := by
  have e : (2:ℂ)^κ = ((2^κ:ℝ):ℂ) := by push_cast;rfl
  rw [point,e,Complex.div_ofReal_im,GaussianInt.to_real_im]

def cleared (p : ℤ[X]) (κ : ℕ) (x : G) :=
  eval₂ (Int.castRingHom G) x (p.scaleRoots (2^κ))

def keep (p : ℤ[X]) (κ m : ℕ) (x : G) : Bool :=
  decide ((cleared p κ x).norm * ((2^m:ℤ)^p.natDegree)^2 < ((2^κ:ℤ)^p.natDegree)^2)

theorem complex_value (p : ℤ[X]) (κ : ℕ) (x : G) :
    toC (cleared p κ x) =
    ((2:ℂ)^κ)^p.natDegree * eval₂ (Int.castRingHom ℂ) (point κ x) p := by
  have t : toC.comp (Int.castRingHom G) = Int.castRingHom ℂ := Subsingleton.elim _ _
  rw [cleared,hom_eval₂,t]
  have h := scaleRoots_eval₂_mul (p:=p) (Int.castRingHom ℂ) (point κ x) ((2:ℤ)^κ)
  rw [map_pow,map_ofNat,point,mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))] at h
  exact h

theorem real_value (p : ℤ[X]) (κ : ℕ) (x : G) :
    ((cleared p κ x).norm:ℝ) = (((2:ℝ)^κ)^p.natDegree * residual p (point κ x))^2 := by
  rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
  change ‖toC (cleared p κ x)‖^2 = _
  rw [complex_value,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat]
  rfl

theorem accepts (p : ℤ[X]) (κ m : ℕ) (x : G) :
    keep p κ m x = true ↔ residual p (point κ x) < (1/2^m)^p.natDegree := by
  have hp : 0 ≤ residual p (point κ x) := norm_nonneg _
  rw [keep,decide_eq_true_eq,← Int.cast_lt (R:=ℝ)]
  push_cast
  rw [real_value,← mul_pow,sq_lt_sq₀ (by positivity) (by positivity),
    mul_assoc,mul_lt_iff_lt_one_right (by positivity),div_pow,one_pow,
    lt_div_iff₀ (by positivity)]

end SU8.RootIsolation
