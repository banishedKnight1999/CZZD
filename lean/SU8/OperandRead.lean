import SU8.StoredBus

/-! Every active row is read by a bounded program. A variable-offset copy pays once
for the entire source address and once per requested bit. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

def allot (B n : ℕ) := width B * n

theorem allot_min (B n : ℕ) : n ≤ allot B n :=
  Nat.le_mul_of_pos_left n (width_pos B)

theorem allot_add (B m n : ℕ) : allot B (m+n) = allot B m + allot B n := Nat.mul_add _ _ _

theorem allot_mono (h : m ≤ n) : allot B m ≤ allot B n := Nat.mul_le_mul_left _ h

theorem allot_base (B n : ℕ) : width B ≤ allot B (n+1) :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem row_short (w : Word) (hw : w.length ≤ B) :
    Exec Γ beginVector (string w) (row w) (1100*allot B (w.length+1)) := by
  apply (row_exec w).pad
  have := Nat.mul_le_mul_right w.length (width_mono hw)
  have := allot_min B w.length
  have := width_pos B
  simp only [allot,mul_assoc,add_mul,mul_add,mul_one,one_mul] at *
  omega

def args (n x y : ℕ) (a : Data) :=
  Data.node (number n) (.node (numbers x y) a)

def widthArg := left
def firstArg := seq (seq right left) left
def secondArg := seq (seq right left) right
def sourceArg := seq right right

theorem firstArg_exec : Exec Γ firstArg (args n x y a) (number x) 5 :=
  Exec.snd.first.first

theorem secondArg_exec : Exec Γ secondArg (args n x y a) (number y) 5 :=
  Exec.snd.first.second

theorem sourceArg_exec : Exec Γ sourceArg (args n x y a) a 3 := Exec.snd.second

def copyOp := seq
  (pair left (pair secondArg (seq (pair firstArg sourceArg) readSlot))) slice

theorem Stored.copy (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B) :
    Exec Γ copyOp (args n x y a) (string (bits n (f x/2^y)))
      (21000*allot B (n+1)+400*(width x+width y)) := by
  obtain ⟨b,e,u⟩ := h.fetch (Γ:=Γ) x
  have c := ((firstArg_exec (n:=n) (y:=y)).pair sourceArg_exec).seq e
  have d := u.slice (Γ:=Γ) y hn
  refine ((Exec.fst.pair (secondArg_exec.pair c)).seq d).pad ?_
  have := allot_base B n
  have := width_pos B
  unfold allot at *
  simp only [mul_assoc]
  omega

def inputWord (i : ℕ) :=
  seq (pair left (pair nil (seq (pair (literal (IndexBits.code i)) sourceArg) readSlot))) slice

theorem Stored.inputWord (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B) (hi : j ≤ 2) :
    Exec Γ (RAM.inputWord j) (args n x y a) (string (bits n (f j))) (24000*allot B (n+1)) := by
  obtain ⟨b,e,u⟩ := h.fetch (Γ:=Γ) j
  have c := ((number_lit j).pair (sourceArg_exec (n:=n) (x:=x) (y:=y))).seq e
  have d := u.slice (Γ:=Γ) 0 hn
  rw [number_zero,pow_zero,Nat.div_one] at d
  refine ((Exec.fst.pair (Exec.nil.pair c)).seq d).pad ?_
  have := allot_base B n
  have := width_pos B
  have := width_le (n:=2) (by omega : j < 2^2)
  rw [show width 0 = 1 by simp [width]]
  unfold allot at *
  simp only [mul_assoc]
  omega

end SU8.RAM
