import SU8.RealProduct

/-! A zero test terminates at the height of a single integral
dependence relation. Negative and positive values are distinguished
with the same precision. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

open SU8.RootIsolation

theorem A.positive (h : A S r) : B S (fun i x => decide (0 < r i x)) := by
  obtain ⟨C,w⟩ := h.algebraic.height
  have u := ((Linear.bits S).mul C).add (Linear.const S 3)
  obtain ⟨m,g,e⟩ := h.dyadic _ u
  apply ((Z.const S 1).lt g).congr
  intro i x
  obtain ⟨_,t⟩ := w i x
  have v := (exact_decision t _ (e i x).scaled).1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← v,classify]
  split_ifs <;> norm_num [*]

theorem A.lt (h : A S r) (g : A S s) : B S (fun i x => decide (r i x < s i x)) :=
  (g.sub h).positive.congr fun _ _ => by simp

theorem A.le (h : A S r) (g : A S s) : B S (fun i x => decide (r i x ≤ s i x)) :=
  (g.lt h).not.congr fun _ _ => by apply Bool.eq_iff_iff.mpr;simp

theorem A.eq (h : A S r) (g : A S s) : B S (fun i x => decide (r i x = s i x)) :=
  ((h.le g).and (g.le h)).congr fun _ _ => by apply Bool.eq_iff_iff.mpr;simp [le_antisymm_iff]

theorem A.max (h : A S r) (g : A S s) : A S (fun i x => max (r i x) (s i x)) :=
  (A.ite (h.le g) g h).congr fun _ _ => by simp [max_def]

theorem A.min (h : A S r) (g : A S s) : A S (fun i x => min (r i x) (s i x)) :=
  (A.ite (h.le g) h g).congr fun _ _ => by simp [min_def]

theorem A.abs (h : A S r) : A S (fun i x => |r i x|) :=
  (h.max h.neg).congr fun _ _ => abs_eq_max_neg.symm

end SU8.Circuit
