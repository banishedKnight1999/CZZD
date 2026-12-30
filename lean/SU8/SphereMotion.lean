import SU8.SphericalDigits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Differentiate the inverse projection along the straight
segment from the exact chart coordinates to the rounded ones. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def radial (p : ℕ) (x : Sphere d) (t : ℝ) :=
  ∑ j, segment p x t j * delta p x j

def tangent (p : ℕ) (x : Sphere d) (t : ℝ) : Fin (d+1) → ℝ :=
  let r := norm2 (segment p x t)
  let b := radial p x t
  Fin.cons (-4*b/(1+r)^2)
    (fun i => (2*(1+r)*delta p x i - 4*b*segment p x t i)/(1+r)^2)

theorem segment_der (x : Sphere d) (i : Fin d) (p : ℕ) (t : ℝ) :
    HasDerivAt (fun s => segment p x s i) (delta p x i) t := by
  simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (delta p x i)).const_add (project x i))

theorem norm_der (x : Sphere d) (p : ℕ) (t : ℝ) :
    HasDerivAt (fun s => norm2 (segment p x s)) (2 * radial p x t) t := by
  have h := HasDerivAt.sum (u:=Finset.univ) (fun i _ => (segment_der x i p t).pow 2)
  simpa [norm2,radial,Finset.mul_sum,mul_assoc] using h

theorem route_der (p : ℕ) (x : Sphere d) (t : ℝ) (i : Fin (d+1)) :
    HasDerivAt (fun s => (route p x s).val i) (tangent p x t i) t := by
  have h := norm_der x p t
  have a := h.const_add 1
  have b : 0 ≤ norm2 (segment p x t) := Finset.sum_nonneg fun j _ => sq_nonneg _
  have c : 1 + norm2 (segment p x t) ≠ 0 := by linarith
  cases i using Fin.cases with
  | zero =>
    simp only [route,point,Fin.cons_zero,tangent]
    convert (h.const_sub 1).div a c using 1
    ring
  | succ i =>
    simp only [route,point,Fin.cons_succ,tangent]
    convert ((segment_der x i p t).const_mul 2).div a c using 1
    ring

theorem tangent_bound (p : ℕ) (x : Sphere d) (t : ℝ) :
    ∑ i, tangent p x t i ^ 2 ≤ (d:ℝ) / denom p ^ 2 := by
  rw [Fin.sum_univ_succ]
  exact chart_speed_bound p (project x) (segment p x t)

end SU8.Rounding
