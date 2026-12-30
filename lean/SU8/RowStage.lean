import SU8.ChoiceStage

/-! Fixed trees of bounded lists. Each entry is computed on the
whole input domain, and a data-dependent branch uses a computed
wire. No bound depends on the values selected by a branch. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

inductive Rows (S : Stage) {α : Type} (P : Val S α → Prop) : Val S (List α) → Prop
  | nil : Rows S P (fun _ _ => [])
  | cons {u : Val S α} {l : Val S (List α)} : P u → Rows S P l →
      Rows S P (fun i x => u i x :: l i x)
  | branch {c : Val S Bool} {l m : Val S (List α)} : B S c → Rows S P l → Rows S P m →
      Rows S P (fun i x => if c i x then l i x else m i x)

variable {α β : Type} {P : Val S α → Prop} {Q : Val S β → Prop}
  {l m : Val S (List α)} {u v : Val S α}

theorem Rows.congr (h : Rows S P l) (e : ∀ i x, l i x = m i x) : Rows S P m :=
  (funext fun i => funext (e i) : l = m) ▸ h

theorem Rows.length (h : Rows S P l) : N S (fun i x => (l i x).length) := by
  induction h with
  | nil => exact N.const S 0
  | cons _ _ ih => exact ih.add (N.const _ 1)
  | branch e _ _ il ir =>
    apply (N.ite e il ir).congr;intro i x;dsimp only;split <;> rfl

theorem Rows.bound (h : Rows S P l) : ∃ n, ∀ i x, (l i x).length ≤ n := by
  induction h with
  | nil => exact ⟨0,fun _ _ => le_rfl⟩
  | cons _ _ ih =>
    obtain ⟨n,w⟩ := ih
    exact ⟨n+1,fun i x => Nat.succ_le_succ (w i x)⟩
  | branch _ _ _ il ir =>
    obtain ⟨n,w⟩ := il
    obtain ⟨m,b⟩ := ir
    exact ⟨max n m,fun i x => by
      dsimp only
      split
      · exact (w i x).trans (le_max_left _ _)
      · exact (b i x).trans (le_max_right _ _)⟩

theorem Rows.append (h : Rows S P l) (g : Rows S P m) :
    Rows S P (fun i x => l i x ++ m i x) := by
  induction h with
  | nil => simpa using g
  | cons e _ ih => exact .cons e ih
  | branch e _ _ il ir =>
    apply (Rows.branch e il ir).congr;intro i x;dsimp only;split <;> rfl

theorem Rows.map (h : Rows S P l) (f : Val S (α → β))
    (e : ∀ a, P a → Q (fun i x => f i x (a i x))) :
    Rows S Q (fun i x => (l i x).map (f i x)) := by
  induction h with
  | nil => exact .nil
  | cons b _ ih => exact .cons (e _ b) ih
  | branch w _ _ il ir =>
    apply (Rows.branch w il ir).congr;intro i x;dsimp only;split <;> rfl

theorem Rows.flatMap (h : Rows S P l) (f : Val S (α → List β))
    (e : ∀ a, P a → Rows S Q (fun i x => f i x (a i x))) :
    Rows S Q (fun i x => (l i x).flatMap (f i x)) := by
  induction h with
  | nil => exact .nil
  | cons b _ ih => exact (e _ b).append ih
  | branch w _ _ il ir =>
    apply (Rows.branch w il ir).congr;intro i x;dsimp only;split <;> rfl

theorem Rows.filter (h : Rows S P l) (f : Val S (α → Bool))
    (e : ∀ a, P a → B S (fun i x => f i x (a i x))) :
    Rows S P (fun i x => (l i x).filter (f i x)) := by
  induction h with
  | nil => exact .nil
  | cons b _ ih =>
    apply (Rows.branch (e _ b) (.cons b ih) ih).congr
    intro i x;simp only [List.filter_cons]
  | branch w _ _ il ir =>
    apply (Rows.branch w il ir).congr;intro i x;dsimp only;split <;> rfl

theorem Rows.fixed (s : List β) (f : Val S (β → α))
    (e : ∀ b ∈ s, P (fun i x => f i x b)) : Rows S P (fun i x => s.map (f i x)) := by
  induction s with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (e a (by simp)) (ih (fun j hj => e j (by simp [hj])))

end SU8.Circuit
