import SU8.MatrixStage

/-! The sign chart is selected row by row. Each comparison
is a comparison of squared Gaussian determinant norms. -/
open Matrix SU8.RootIsolation
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {α : Type} {u v : Val S G} {p : S.Shape → ℕ}

variable {n : ℕ} {M L : Val S (Proxy.Mat G n)}
  {f : Val S (Fin (n+1) → G)} {t : Val S (Fin (n+1) → Bool)}

def Entries (S : Stage) {α : Type} (f : Val S (α → G)) :=
  ∀ j, Gaussian S (fun i x => f i x j)

theorem Entries.update (h : Entries S f) (j : Fin (n+1)) (e : Gaussian S u) :
    Entries S (fun i x => Function.update (f i x) j (u i x)) := by
  intro l
  by_cases g : l = j
  · subst l;simpa using e
  · simpa [Function.update_of_ne g] using h l

theorem GM.weight (h : GM S M) (g : Entries S f) (e : Linear S p) :
    Z S (fun i x => IntegerSigns.weight (p i) (M i x) (f i x)) :=
  (((GM.const S (1 : Proxy.Mat G n)).smul (e.add (Linear.const S 54)).complex).add
    ((GM.diagonal (f:=f) g).mul h)).det.norm

theorem GM.prefer (h : GM S M) (g : Entries S f) (e : Linear S p) (j : Fin (n+1)) :
    Gaussian S (fun i x => IntegerSigns.prefer (p i) (M i x) (f i x) j) := by
  have a := h.weight (g.update j (Gaussian.const S (-1))) e
  have b := h.weight (g.update j (Gaussian.const S 1)) e
  apply (Gaussian.ite (a.le b) (Gaussian.const S 1) (Gaussian.const S (-1))).congr
  intro i x;simp only [IntegerSigns.prefer,decide_eq_true_eq]

theorem GM.rows (h : GM S M) (e : Linear S p) (j : ℕ) :
    Entries S (fun i x => IntegerSigns.run (p i) (M i x) j) := by
  induction j with
  | zero => exact fun _ => Gaussian.const S 0
  | succ j ih =>
    by_cases b : j < n+1
    · simp only [IntegerSigns.run,dif_pos b]
      exact ih.update ⟨j,b⟩ (h.prefer ih e ⟨j,b⟩)
    · simpa only [IntegerSigns.run,dif_neg b] using ih

theorem GM.pick (h : GM S M) (e : Linear S p) (j : Fin (n+1)) :
    B S (fun i x => IntegerSigns.pick (p i) (M i x) j) :=
  (h.rows e (n+1) j).eq (Gaussian.const S 1)

theorem GM.signs (h : ∀ j, B S (fun i x => t i x j)) :
    GM S (fun i x => Proxy.signs G (t i x)) :=
  GM.diagonal (f:=fun i x j => if t i x j then 1 else -1)
    (fun j => Gaussian.ite (h j) (Gaussian.const S 1) (Gaussian.const S (-1)))

end SU8.Circuit
