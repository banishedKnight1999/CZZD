import SU8.BoundedRows

/-! Bounds for every address row, including intermediate sums and the last carry. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
theorem strip_size (g : Writer P) (n j : ℕ) (t : Buffer P) :
    (strip g n j t).2.length = n := by
  induction n generalizing t j with
  | zero => rfl
  | succ n ih => simp only [strip,List.length_cons,ih]

theorem ripple_size (a f : Line P) (n j : ℕ) (t : Buffer P) (p : Pin P) :
    (ripple a f n j t p).2.length = n+1 := by
  induction n generalizing t j p with
  | zero => rfl
  | succ n ih => simp only [ripple,List.length_cons,ih]

theorem tab_size (n : ℕ) (g : ℕ → Pin P) : (tab n g).cells.size = n := by
  simp [tab]

theorem digits_size (n : ℕ) (t : Buffer P) (g : Writer P) :
    (digits n t g).2.cells.size = n := by
  simp only [digits,cached,List.size_toArray,strip_size]

theorem adder_size (n : ℕ) (t : Buffer P) (a f : Line P) (p : Pin P) :
    (addRows n t a f p).2.cells.size = n+1 := by
  simp only [addRows,cached,List.size_toArray,ripple_size]

theorem flag_size (a : Pin P) : (flag a).cells.size = 1 := rfl

theorem single_size (t : Buffer P) (z : Rows P) (o : UnitOp) :
    (single t z o).2.cells.size ≤ o.fee := by
  cases o <;> simp only [single,UnitOp.fee,slice,fixed,moved,tab_size,plusLine,
    adder_size,minusLine,cmpLine,difference,flag_size,selectLine,digits_size] <;> omega

def Fits (k : ℕ) (s : Archive P) := s.size ≤ k ∧ ∀ i, (peek s i).cells.size ≤ k

theorem Fits.blank (k : ℕ) : Fits k (#[] : Archive P) := by
  constructor
  · exact Nat.zero_le _
  intro i
  simp [peek,Wiring.blank]

theorem Fits.one (h₁ : 1 ≤ k) (h : a.cells.size ≤ k) : Fits k (#[].push a) := by
  constructor
  · exact h₁
  intro i
  cases i with
  | zero => rw [peek_zero];exact h
  | succ i => rw [peek_succ];exact (Fits.blank _).2 _

end SU8.Wiring
