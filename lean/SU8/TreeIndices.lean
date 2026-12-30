import SU8.TreeDivision
import SU8.UniqueDigits

/-! The seven index operations use the same bit algorithms as the public index
bounds. Comparisons and address increments need one linear scan. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

open SU8.Generator

def numbers (x y : ℕ) := Data.node (number x) (number y)

def operate : Arith → Cmd
  | .plus => plus
  | .minus => seq minus left
  | .times => multiply
  | .div => quotient true
  | .rem => quotient false
  | .exponent => seq left twoPower
  | .logarithm => seq (seq left right) countBits

theorem operate_exec (op : Arith) (s t : Word) :
    Exec Γ (operate op) (words s t) (string (IndexBits.apply op s t).value)
      (32*(IndexBits.apply op s t).steps + 4) := by
  cases op with
  | plus => exact (plus_exec s t).pad (by simp only [IndexBits.apply];omega)
  | minus => exact (minus_exec s t).first.pad (by simp only [IndexBits.apply];omega)
  | times => exact (multiply_exec s t).pad (Nat.le_add_right _ _)
  | div => exact (quotient_exec s t true).pad (Nat.le_add_right _ _)
  | rem => exact (quotient_exec s t false).pad (Nat.le_add_right _ _)
  | exponent => exact (twoPower_exec s).toLeft.pad (by simp only [IndexBits.apply];omega)
  | logarithm =>
    exact ((Exec.fst.seq (word_tail s)).seq
      (countBits_exec s.tail)).pad (by simp only [IndexBits.apply];omega)

theorem compute (op : Arith) (x y : ℕ) :
    Exec Γ (operate op) (numbers x y) (number (op.val x y)) (32*op.cost x y + 4) := by
  have e := operate_exec (Γ:=Γ) op (code x) (code y)
  rw [data_eq (apply_spec op (code_spec x) (code_spec y))] at e
  exact e.pad (by have := apply_cost op (code_spec x) (code_spec y);omega)

theorem add_num (x y : ℕ) :
    Exec Γ plus (numbers x y) (number (x+y)) (144*(max (width x) (width y)+1)) := by
  have e := plus_exec (Γ:=Γ) (code x) (code y)
  rw [data_eq (show IndexBits.Holds (x+y) (add (code x) (code y)) from
    apply_spec .plus (code_spec x) (code_spec y))] at e
  exact e.pad (by have := code_short x;have := code_short y;unfold columns;omega)

theorem sub_num (x y : ℕ) :
    Exec Γ minus (numbers x y) (.node (number (x-y)) (RAM.digit (decide (x<y))))
      (144*(max (width x) (width y)+1)) := by
  have d := subtract_spec (code x) (code y)
  rw [code_read,code_read] at d
  have t : (subtract (code x) (code y)).2 = decide (x<y) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact d.2
  have e := minus_exec (Γ:=Γ) (code x) (code y)
  rw [result,data_eq d.1,t] at e
  exact e.pad (by have := code_short x;have := code_short y;unfold columns;omega)

end SU8.RAM
