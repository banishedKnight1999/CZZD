import SU8.TreeMachine

/-! The null pointer is zero. Every nonzero pointer names a pair of earlier
pointers. The immutable heap grows by one cell per constructor. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

abbrev Heap := Array (ℕ × ℕ)

inductive Holds (u : Heap) : ℕ → Data → Prop where
  | nil : Holds u 0 .nil
  | node {a b : Data} : u[i]? = some (x,y) → Holds u x a → Holds u y b →
      x ≤ i → y ≤ i → Holds u (i+1) (.node a b)

def Keeps (u v : Heap) :=
  u.size ≤ v.size ∧ ∀ i, i < u.size → v[i]? = u[i]?

def fetch (u : Heap) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 => u[i]?.getD (0,0)

variable {u v w : Heap} {x y z : ℕ}

theorem Keeps.refl (u : Heap) : Keeps u u := ⟨le_rfl,fun _ _ => rfl⟩

theorem Keeps.trans (e : Keeps u v) (f : Keeps v w) : Keeps u w :=
  ⟨e.1.trans f.1,fun i h => (f.2 i (h.trans_le e.1)).trans (e.2 i h)⟩

theorem Keeps.push (u : Heap) (d : ℕ × ℕ) : Keeps u (u.push d) := by
  refine ⟨by simp,fun i h => ?_⟩
  rw [Array.getElem?_push_lt h,Array.getElem?_eq_getElem h]

theorem Holds.bound (h : Holds u x a) : x ≤ u.size := by
  cases h with
  | nil => exact Nat.zero_le _
  | node e _ _ _ _ => exact Array.getElem?_eq_some_iff.mp e |>.choose

theorem Holds.keep (h : Holds u x a) (e : Keeps u v) : Holds v x a := by
  induction h with
  | nil => exact .nil
  | node d _ _ i j ix iy =>
    exact .node ((e.2 _ (Array.getElem?_eq_some_iff.mp d).choose).trans d) ix iy i j

theorem Holds.fetch_left (h : Holds u x a) : Holds u (fetch u x).1 a.left := by
  cases h with
  | nil => exact .nil
  | node e k _ _ _ => simpa only [fetch,e] using k

theorem Holds.fetch_right (h : Holds u x a) : Holds u (fetch u x).2 a.right := by
  cases h with
  | nil => exact .nil
  | node e _ k _ _ => simpa only [fetch,e] using k

theorem Holds.alloc (s : Holds u x a) (t : Holds u y b) :
    Holds (u.push (x,y)) (u.size+1) (.node a b) :=
  .node (by simp) (s.keep (.push _ _)) (t.keep (.push _ _)) s.bound t.bound

theorem Holds.is_nil (h : Holds u x .nil) : x = 0 := by cases h;rfl

theorem Holds.nonzero (h : Holds u x (.node a b)) : x ≠ 0 := by cases h;omega

end SU8.RAM
