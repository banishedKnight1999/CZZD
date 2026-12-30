import SU8.RegisterOps

/-! A loop frame uses four private registers and a copy of the outer registers. The
fourth register holds the stopping index and is not an address of the body. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Program
open SU8.BitNetwork (Quasi)
variable {x : Bus} {l : Limits} {P Q : Type}
structure Layout (P : Type) where
  slots : ℕ
  index : P → ℕ
  fits : ∀ p, index p < slots

def Layout.inside (a : Layout P) : Layout (Frame P) where
  slots := a.slots + 4
  index
    | .source p => a.index p + 4
    | .index => 0
    | .first => 1
    | .second => 2
  fits := by
    intro p
    cases p with
    | index | first | second => simp
    | source p => simpa using a.fits p

def Ready (l : Limits) (a : Layout P) (r : P → ℕ) (x : Bus) :=
  ∀ p, x (a.index p) = cut l.width (r p)

def Regular (l : Limits) := 1 ≤ l.n ∧ 1 ≤ l.k

theorem Regular.pos (e : Regular l) : 1 ≤ l.width :=
  Nat.mul_pos e.2 e.1

theorem Regular.counter (e : Regular l) (h : j ≤ l.count) : j < 2^l.width := by
  have t : Division.rounds l.n ≤ l.n := Nat.log_lt_self 2 (Nat.ne_of_gt e.1)
  exact (h.trans (Nat.mul_le_mul_left _ t)).trans_lt Nat.lt_two_pow_self

structure Stored (l : Limits) (a : Layout P) (r : P → ℕ) (j c : ℕ) (s : ℕ × ℕ) (x : Bus) : Prop where
  index : x 0 = j
  first : x 1 = s.1
  second : x 2 = s.2
  endAt : x 3 = c
  copied : ∀ p, x (a.index p + 4) = cut l.width (r p)

variable {a : Layout P} {r : P → ℕ} {s : ℕ × ℕ} {c : ℕ}

theorem Stored.ready (h : Stored l a r j c s x)
    (hj : j < 2^l.width) (u : s.1 < 2^l.width) (v : s.2 < 2^l.width) :
    Ready l a.inside (frame r j s) x := by
  intro p
  cases p with
  | source p => exact h.copied p
  | index => exact h.index.trans (cut_eq hj).symm
  | first => exact h.first.trans (cut_eq u).symm
  | second => exact h.second.trans (cut_eq v).symm

def stack (a b c d rest : Sheet) := pair a (pair b (pair c (pair d rest)))

theorem stack_eval (x : Bus) (p q u v rest : Sheet) :
    let t := (stack p q u v rest).run x
    t 0 = val p x ∧ t 1 = val q x ∧ t 2 = val u x ∧ t 3 = val v x ∧
    ∀ j, t (j+4) = rest.run x j := by
  dsimp only [stack]
  refine ⟨pair_zero _ _ _,?_,?_,?_,?_⟩
  · rw [pair_next _ _ _ 0,pair_zero]
  · rw [pair_next _ _ _ 1,pair_next _ _ _ 0,pair_zero]
  · rw [pair_next _ _ _ 2,pair_next _ _ _ 1,pair_next _ _ _ 0,pair_zero]
  intro j
  rw [pair_next _ _ _ (j+3),pair_next _ _ _ (j+2),pair_next _ _ _ (j+1),pair_next _ _ _ j]

end SU8.Board
