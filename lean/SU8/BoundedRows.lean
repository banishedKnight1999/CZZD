import SU8.SheetWires

/-! Read a large row index or bit offset once. Clamping to the past-the-end sentinel
preserves every generated pin. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
def restrict (s : Archive P) : UnitOp → UnitOp
  | .copy i d n =>
    let j := min i s.size
    .copy j (min d (peek s j).cells.size) n
  | .lit n x => .lit n (x%2^n)
  | op => op

theorem restrict_fee (s : Archive P) (o : UnitOp) :
    (restrict s o).fee = o.fee := by cases o <;> rfl

theorem clipped (s : Archive P) (i : ℕ) : peek s (min i s.size) = peek s i := by
  by_cases e : i < s.size
  · rw [min_eq_left e.le]
  rw [min_eq_right (by omega),peek,peek,if_neg e,if_neg (Nat.lt_irrefl _)]

theorem offset (a : Line P) (i d : ℕ) :
    a (i+min d a.cells.size) = a (i+d) := by
  by_cases e : d ≤ a.cells.size
  · rw [min_eq_left e]
  rw [min_eq_right (by omega),Line.atBit,Line.atBit,Array.getElem?_eq_none (by omega),
    Array.getElem?_eq_none (by omega)]

theorem clipped_slice (a : Line P) (n d : ℕ) :
    slice a n (min d a.cells.size) = slice a n d := by
  have e : tailFrom a (min d a.cells.size) = tailFrom a d := funext (fun i => offset a i d)
  rw [slice,slice,e]

theorem clipped_lit (P : Type) (n x : ℕ) :
    fixed P n (x%2^n) = fixed P n x := by
  simp only [fixed,tab]
  congr 2
  funext i
  simp [Nat.testBit_mod_two_pow,i.isLt]

theorem bounded_single (s : Archive P) (o : UnitOp) (t : Buffer P) :
    single t (peek s) (restrict s o) = single t (peek s) o := by
  cases o <;> try rfl
  · rw [restrict,single,single,clipped,clipped_slice]
  rw [restrict,single,single,clipped_lit]

end SU8.Wiring
