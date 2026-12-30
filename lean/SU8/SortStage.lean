import SU8.ListTests

/-! A stable insertion circuit for the list returned by mergeSort.
Lists here have fixed upper bounds independent of precision. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {α β : Type} {P : Val S α → Prop} {Q : Val S β → Prop}
  {l m : Val S (List α)} {u v : Val S α}

def insertAt (f : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b::l => if f a b then a::b::l else b::insertAt f a l

theorem insertion (f : α → α → Bool) (t : ∀ a b c, f a b → f b c → f a c)
    (s : ∀ a b, f a b || f b a) (a : α) (l : List α) :
    (a::l).mergeSort f = insertAt f a (l.mergeSort f) := by
  obtain ⟨r,q,h,g,e⟩ := List.mergeSort_cons t s a l
  have w := List.sorted_mergeSort t s (a::l)
  rw [h] at w
  rw [h,g]
  have m := (List.pairwise_cons.mp (List.pairwise_append.mp w).2.1).1
  clear h g w
  induction r with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      have y := m b (by simp)
      simp [insertAt,y]
  | cons b r ih =>
    have p := e b (by simp)
    have y : f a b = false := by simpa using p
    simp only [List.cons_append,insertAt,y,Bool.false_eq_true,if_false]
    exact congrArg (b::·) (ih fun j hj => e j (by simp [hj]))

theorem Rows.insert (h : Rows S P l) (g : P u) (f : α → α → Bool)
    (e : ∀ a b, P a → P b → B S (fun i x => f (a i x) (b i x))) :
    Rows S P (fun i x => insertAt f (u i x) (l i x)) := by
  induction h with
  | nil => exact .cons g .nil
  | cons b v ih =>
    apply (Rows.branch (e _ _ g b) (.cons g (.cons b v)) (.cons b ih)).congr
    intro i x;rw [insertAt]
  | branch w _ _ il ir =>
    apply (Rows.branch w il ir).congr;intro i x;dsimp only;split <;> rfl

theorem Rows.sort (h : Rows S P l) (f : α → α → Bool)
    (t : ∀ a b c, f a b → f b c → f a c) (s : ∀ a b, f a b || f b a)
    (e : ∀ a b, P a → P b → B S (fun i x => f (a i x) (b i x))) :
    Rows S P (fun i x => (l i x).mergeSort f) := by
  induction h with
  | nil => simp only [List.mergeSort_nil];exact .nil
  | cons b _ ih =>
    apply (ih.insert b f e).congr
    intro i x;rw [insertion f t s]
  | branch w _ _ il ir =>
    apply (Rows.branch w il ir).congr;intro i x;dsimp only;split <;> rfl

end SU8.Circuit
