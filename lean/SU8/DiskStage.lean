import SU8.SortStage
import SU8.GridOutputs

/-! The rational disk tests use the integer numerators and common
public denominators. Sorting preserves the approximation stream
associated with each representative. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

open SU8.IsolationDisk SU8.SpectrumHeight
variable {n : ℕ} {a₁ a₂ : Val S Disk}

def Produced (S : Stage) (p : Val S ℤ[X]) (n : ℕ) (l : S.Shape → ℕ)
    (a : Val S Disk) :=
  ∃ b, Gaussian S b ∧ ∀ i x, a i x = disk n (l i) (p i x) (b i x)

theorem Produced.closed (S : Stage) (p : Val S ℤ[X]) (n : ℕ) (l : S.Shape → ℕ) :
    Closed S (Produced S p n l) := by
  rintro c a b h ⟨u,r,y⟩ ⟨v,s,w⟩
  refine ⟨_,Gaussian.closed S h r s,fun i x => ?_⟩
  dsimp only
  split
  · exact y i x
  · exact w i x

theorem Produced.before (h : Produced S p n l a₁) (g : Produced S p n l a₂) :
    B S (fun i x => IsolationDisk.before (a₁ i x) (a₂ i x)) := by
  obtain ⟨u,r,y⟩ := h
  obtain ⟨v,s,w⟩ := g
  apply (r.re.le s.re).congr
  intro i x
  rw [y,w]
  apply Bool.eq_iff_iff.mpr
  simp only [IsolationDisk.before,disk,decide_eq_true_eq]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  norm_cast

theorem Produced.meets (h : Produced S p n l a₁) (d : Linear S l) :
    B S (fun i x => IsolationDisk.meets (a₁ i x)) := by
  obtain ⟨u,r,y⟩ := h
  have a := d.precision n
  have b := d.grid a n
  apply ((r.im.abs.mul a.integer).le b.integer).congr
  intro i x
  rw [y]
  apply Bool.eq_iff_iff.mpr
  simp only [IsolationDisk.meets,disk,decide_eq_true_eq,abs_div,
    abs_of_pos (by positivity : (0:ℚ) < 2^(bits n (l i) (precision n (l i))))]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem Poly.ordered (h : Poly S p) (d : Linear S l) (n : ℕ) :
    Rows S (Produced S p n l) (fun i x => byReal (isolate n (l i) (p i x))) := by
  have v : Rows S (Produced S p n l) (fun i x => isolate n (l i) (p i x)) :=
    (h.initial d n).map (Q:=Produced S p n l) (fun i x => disk n (l i) (p i x))
      fun _ g => ⟨_,g,fun _ _ => rfl⟩
  apply (v.filter (fun _ _ => IsolationDisk.meets) (fun _ g => g.meets d)).sort before
  · intro a b c h g
    simp only [before,decide_eq_true_eq] at *
    exact h.trans g
  · intro a b
    simp only [Bool.or_eq_true,before,decide_eq_true_eq]
    exact le_total _ _
  · exact fun _ _ a b => a.before b

end SU8.Circuit
