import SU8.IntegerStage
import SU8.ChoiceStage

/-! Signed comparisons and branches. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

theorem Z.ite (e : B S c) (h : Z S z) (g : Z S w) :
    Z S (fun i x => if c i x then z i x else w i x) := by
  constructor
  · apply (N.ite e h.plus g.plus).congr;intro i x;split <;> rfl
  · apply (N.ite e h.minus g.minus).congr;intro i x;split <;> rfl

theorem Z.le (h : Z S z) (g : Z S w) : B S (fun i x => decide (z i x ≤ w i x)) := by
  apply ((h.plus.add g.minus).le (g.plus.add h.minus)).congr
  intro i x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq];omega

theorem Z.lt (h : Z S z) (g : Z S w) : B S (fun i x => decide (z i x < w i x)) :=
  (g.le h).not.congr fun _ _ => by apply Bool.eq_iff_iff.mpr;simp

theorem Z.eq (h : Z S z) (g : Z S w) : B S (fun i x => decide (z i x = w i x)) :=
  ((h.le g).and (g.le h)).congr fun _ _ => by apply Bool.eq_iff_iff.mpr;simp [le_antisymm_iff]

theorem Z.min (h : Z S z) (g : Z S w) : Z S (fun i x => min (z i x) (w i x)) :=
  (Z.ite (h.le g) h g).congr fun _ _ => by simp [min_def]

theorem Z.max (h : Z S z) (g : Z S w) : Z S (fun i x => max (z i x) (w i x)) :=
  (Z.ite (h.le g) g h).congr fun _ _ => by simp [max_def]

theorem Z.abs (h : Z S z) : Z S (fun i x => |z i x|) :=
  (h.max h.neg).congr fun _ _ => abs_eq_max_neg.symm

end SU8.Circuit
