import SU8.RowStage
import SU8.DiskPrune

/-! Finite filtering, pruning and selection retain their bit
bounds under computed predicates. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {α β : Type} {P : Val S α → Prop} {Q : Val S β → Prop}
  {l m : Val S (List α)} {u v : Val S α}

theorem Rows.any (h : Rows S P l) (f : Val S (α → Bool))
    (e : ∀ a, P a → B S (fun i x => f i x (a i x))) :
    B S (fun i x => (l i x).any (f i x)) := by
  induction h with
  | nil => exact B.const S false
  | cons b _ ih => simpa only [List.any_cons] using (e _ b).or ih
  | branch w _ _ il ir =>
    apply (B.ite w il ir).congr;intro i x;dsimp only;split <;> rfl

theorem Rows.prune (h : Rows S P l) (f : Val S (α → α → Bool))
    (e : ∀ a b, P a → P b → B S (fun i x => f i x (a i x) (b i x))) :
    Rows S P (fun i x => RootIsolation.prune (f i x) (l i x)) := by
  induction h with
  | nil => exact .nil
  | @cons u _ b _ ih =>
    have j := ih.any (fun i x => f i x (u i x)) fun a v => e u a b v
    apply (Rows.branch j ih (.cons b ih)).congr
    intro i x;rw [RootIsolation.prune]
  | branch w _ _ il ir =>
    apply (Rows.branch w il ir).congr;intro i x;dsimp only;split <;> rfl

def Closed (S : Stage) (P : Val S α → Prop) :=
  ∀ {c : Val S Bool} {x y}, B S c → P x → P y →
    P (fun i j => if c i j then x i j else y i j)

theorem Rows.find (h : Rows S P l) (p : Closed S P) (a : P u)
    (f : Val S (α → Bool)) (e : ∀ y, P y → B S (fun i x => f i x (y i x))) :
    P (fun i x => ((l i x).find? (f i x)).getD (u i x)) := by
  induction h with
  | nil => exact a
  | @cons y _ b _ ih =>
    convert p (e _ b) b ih using 1
    funext i x;simp only [List.find?_cons];cases f i x (y i x) <;> rfl
  | branch w _ _ il ir =>
    convert p w il ir using 1
    funext i x;dsimp only;split <;> rfl

theorem Rows.entry (h : Rows S P l) (p : Closed S P) (a : P u) (j : ℕ) :
    P (fun i x => (l i x)[j]?.getD (u i x)) := by
  induction h generalizing j with
  | nil => exact a
  | cons b _ ih =>
    cases j with
    | zero => exact b
    | succ j => exact ih j
  | branch w _ _ il ir =>
    convert p w (il j) (ir j) using 1
    funext i x;dsimp only;split <;> rfl

end SU8.Circuit
