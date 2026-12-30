import SU8.UnitWires

/-! Arrays of address rows. Row zero is the most recent entry. Extending the front
writes precisely the requested number of rows. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
abbrev Archive (P : Type) := Array (Line P)

def peek (s : Archive P) (i : ℕ) : Line P :=
  if i < s.size then s[s.size-1-i]?.getD (blank P) else blank P

theorem peek_zero (s : Archive P) (a : Line P) : peek (s.push a) 0 = a := by
  simp [peek,Array.getElem?_push]

theorem peek_succ (s : Archive P) (a : Line P) (i : ℕ) :
    peek (s.push a) (i+1) = peek s i := by
  simp only [peek,Array.size_push,Nat.succ_lt_succ_iff]
  by_cases e : i < s.size
  · have c : s.size+1-1-(i+1) = s.size-1-i := by omega
    have l : s.size-1-i ≠ s.size := by omega
    simp only [if_pos e,c,Array.getElem?_push,if_neg l]
  simp [e]

def extend (s : Archive P) : ℕ → Archive P → Archive P
  | 0, b => b
  | n+1, b => extend s n (b.push (peek s n))

theorem peek_extend (s b : Archive P) (n i : ℕ) :
    peek (extend s n b) i = if i < n then peek s i else peek b (i-n) := by
  induction n generalizing b with
  | zero => simp [extend]
  | succ n ih =>
    rw [extend,ih]
    rcases lt_trichotomy i n with h|rfl|h
    · simp [h,show i < n+1 by omega]
    · simp [peek_zero]
    · rw [if_neg (by omega),if_neg (by omega),show i-n = i-(n+1)+1 by omega,peek_succ]

def Stores (u : P → Bool) (t : Buffer P) (s : Archive P) (w : Bus) :=
  Carries u t (peek s) w

variable {w w' : Bus} {s s' : Archive P}

theorem Stores.mono (h : Stores u t s w) (e : Goes u t b k) : Stores u b s w :=
  Carries.mono h e

theorem empty_eval (t : Buffer P) : Stores u t #[] (fun _ => 0) := by
  intro i
  simp only [peek,Array.size_empty,if_neg (Nat.not_lt_zero _)]
  exact blank_eval _

theorem pack_eval (h : Bits u t a x) : Stores u t (#[].push a) (pack x) := by
  intro i
  cases i with
  | zero => rw [peek_zero];exact h
  | succ i =>
    rw [peek_succ,pack,if_neg (Nat.succ_ne_zero _)]
    exact empty_eval _ _

theorem merge_eval (h : Stores u t s w) (l : Stores u t s' w') (n : ℕ) :
    Stores u t (extend s n s') (merge n w w') := by
  intro i
  rw [peek_extend,merge]
  split
  · exact h _
  · exact l _

end SU8.Wiring
