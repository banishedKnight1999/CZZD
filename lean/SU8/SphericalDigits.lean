import SU8.CodeFactors

/-! Choose the closed hemisphere before projection. Use the
nearest integer with ties away from zero on every coordinate. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def negative (x : Sphere d) : Bool := decide (x.val 0 < 0)
def orient (x : Sphere d) : Sphere d :=
  if x.val 0 < 0 then ⟨-x.val,by simpa using x.property⟩ else x

theorem orient_positive (x : Sphere d) : 0 ≤ (orient x).val 0 := by
  unfold orient
  split
  next h => exact neg_nonneg.mpr h.le
  next h => exact le_of_not_gt h

def project (x : Sphere d) (i : Fin d) :=
  (orient x).val i.succ / (1+(orient x).val 0)

theorem orient_norm (x : Sphere d) :
    (orient x).val 0 ^ 2 + ∑ i : Fin d, (orient x).val i.succ ^ 2 = 1 := by
  simpa only [Fin.sum_univ_succ] using (orient x).property

theorem project_range (x : Sphere d) (i : Fin d) : |project x i| ≤ 1 := by
  have hb := chart_ball (fun j : Fin d => (orient x).val j.succ) _ (orient_positive x) (orient_norm x)
  have hh : project x i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f:=fun j => project x j^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hb
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def digits (p : ℕ) (x : Sphere d) : Block p d :=
  fun i => ⟨nearest (denom p * project x i),field_range p _ (project_range x i)⟩

theorem recover (x : Sphere d) : point (project x) = orient x := by
  have a := chart_roundtrip (fun i : Fin d => (orient x).val i.succ)
    _ (orient_positive x) (orient_norm x)
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact a.1
  | succ i => exact a.2 i

def delta (p : ℕ) (x : Sphere d) := scaled (digits p x) - project x
def segment (p : ℕ) (x : Sphere d) (t : ℝ) := project x + t • delta p x
def route (p : ℕ) (x : Sphere d) (t : ℝ) := point (segment p x t)

theorem start (p : ℕ) (x : Sphere d) : route p x 0 = orient x := by
  simp [route,segment,recover]

theorem finish (p : ℕ) (x : Sphere d) : route p x 1 = decodePoint (digits p x) := by
  simp [route,segment,delta,decodePoint]

end SU8.Rounding
