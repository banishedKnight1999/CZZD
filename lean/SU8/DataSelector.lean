import SU8.OperandRead

/-! Control bits are fetched even at zero output width. Truth tables are compiled
into two binary branches. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

def flag (j : ℕ) :=
  seq (pair nil (seq (pair (literal (IndexBits.code j)) sourceArg) readSlot)) readSlot

theorem Stored.flag (h : Stored B B a f) (n x y : ℕ) (hj : j ≤ 2) :
    Exec Γ (RAM.flag j) (args n x y a) (digit ((f j).testBit 0)) (6000*width B) := by
  obtain ⟨b,e,w,hw,rfl',rfl⟩ := h.fetch (Γ:=Γ) j
  have c := ((number_lit j).pair (sourceArg_exec (n:=n) (x:=x) (y:=y))).seq e
  have d := readSlot_exec (Γ:=Γ) (w.map digit) 0
  rw [number_zero,slot_digit,rfl',List.length_map] at d
  refine ((Exec.nil.pair c).seq d).pad ?_
  have := width_mono hw
  have := width_pos B
  have := width_le (n:=2) (by omega : j < 2^2)
  rw [show width 0 = 1 by simp [width]]
  omega

def selectWord := branch (flag 0) (inputWord 1) (inputWord 2)

theorem Stored.selectWord (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B) :
    Exec Γ RAM.selectWord (args n x y a)
      (string (bits n (if (f 0).testBit 0 then f 1 else f 2))) (31000*allot B (n+1)) := by
  have e := (h.flag (Γ:=Γ) n x y (by decide : 0 ≤ 2)).branch
    (h.inputWord x y hn (by decide : 1 ≤ 2)) (h.inputWord x y hn (by decide : 2 ≤ 2))
  rw [← apply_ite string,← apply_ite (bits n)] at e
  exact e.pad (by have := allot_base B n;have := width_pos B;omega)

def tableWord (T : Net.Table) :=
  pick (flag 0) fun i => pick (flag 1) fun j => literal [T.apply i j]

theorem Stored.tableWord (h : Stored B B a f) (n x y : ℕ) (T : Net.Table) :
    Exec Γ (RAM.tableWord T) (args n x y a)
      (string [T.apply ((f 0).testBit 0) ((f 1).testBit 0)]) (13000*width B) := by
  refine Exec.pad (m := 6000*width B+(6000*width B+5+1)+1) ?_ (by have := width_pos B;omega)
  unfold RAM.tableWord
  apply (h.flag n x y (by decide : 0 ≤ 2)).pick
  apply (h.flag n x y (by decide : 1 ≤ 2)).pick
  exact literal_exec [_]

def setWord := seq (pair left (pair nil (seq firstArg beginVector))) slice

theorem setWord_exec (a : Data) (y : ℕ) (hn : n ≤ B) (hx : width x ≤ B) :
    Exec Γ setWord (args n x y a) (string (bits n x))
      (22000*allot B (n+width x+1)) := by
  have c := (firstArg_exec (Γ:=Γ) (n:=n) (y:=y) (a:=a)).seq
    (row_short (IndexBits.code x) ((code_short _).trans hx))
  have d := slice_bits (Γ:=Γ) (IndexBits.code x) 0 ((code_short _).trans hx) hn
  rw [number_zero,code_read,pow_zero,Nat.div_one] at d
  refine ((Exec.fst.pair (Exec.nil.pair c)).seq d).pad ?_
  have := allot_mono (B:=B) (code_short x)
  have := width_pos B
  rw [show width 0 = 1 by simp [width]]
  simp only [allot,mul_assoc,mul_add,mul_one] at *
  omega

end SU8.RAM
