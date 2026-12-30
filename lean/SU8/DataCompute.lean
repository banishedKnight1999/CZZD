import SU8.OperandRead

/-! The two input rows are padded on the right. The borrow from the reversed
subtraction decides the non-strict comparison. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

open IndexBits (add add_size add_value subtract subtract_spec columns zeros code)

def twoInputs (x y : ℕ) := pair (inputWord x) (inputWord y)

theorem Stored.twoInputs (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B)
    (hj : j ≤ 2) (hk : k ≤ 2) :
    Exec Γ (RAM.twoInputs j k) (args n x y a)
      (words (bits n (f j)) (bits n (f k))) (49000*allot B (n+1)) :=
  ((h.inputWord x y hn hj).pair (h.inputWord x y hn hk)).pad
    (by have := allot_min B (n+1);omega)

def sumWord := seq (twoInputs 0 1) plus

theorem Stored.sumWord (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B) :
    Exec Γ RAM.sumWord (args n x y a)
      (string (add (bits n (f 0)) (bits n (f 1)))) (50000*allot B (n+1)) := by
  have e := h.twoInputs (Γ:=Γ) x y hn (by decide : 0 ≤ 2) (by decide : 1 ≤ 2)
  refine (e.seq (plus_exec _ _)).pad ?_
  simp only [columns,bits_length,max_self]
  have := allot_min B (n+1)
  omega

def diffWord := seq (twoInputs 0 1) (seq minus left)

theorem Stored.diffWord (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B) :
    Exec Γ RAM.diffWord (args n x y a)
      (string (subtract (bits n (f 0)) (bits n (f 1))).1) (50000*allot B (n+1)) := by
  have e := h.twoInputs (Γ:=Γ) x y hn (by decide : 0 ≤ 2) (by decide : 1 ≤ 2)
  refine (e.seq (minus_exec _ _).first).pad ?_
  simp only [columns,bits_length,max_self]
  have := allot_min B (n+1)
  omega

theorem diff_short (w v : Word) : (subtract w v).1.length ≤ max w.length v.length := by
  simp only [subtract]
  split
  · exact Nat.zero_le _
  exact (IndexBits.store_short _).trans_eq (IndexBits.subLoop_length _ _ _ _)

def cmpWord := pick (seq (twoInputs 1 0) (seq minus right)) fun c => literal [!c]

theorem Stored.cmpWord (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B) :
    Exec Γ RAM.cmpWord (args n x y a)
      (string [decide (cut n (f 0) ≤ cut n (f 1))]) (50000*allot B (n+1)) := by
  have e := h.twoInputs (Γ:=Γ) x y hn (by decide : 1 ≤ 2) (by decide : 0 ≤ 2)
  have u := e.seq (minus_exec _ _).second
  have d : (subtract (bits n (f 1)) (bits n (f 0))).2 =
      decide (cut n (f 1) < cut n (f 0)) := by
    apply Bool.eq_iff_iff.mpr
    rw [(subtract_spec _ _).2,read_bits,read_bits,decide_eq_true_eq]
  have s := u.pick (f:=fun c => literal [!c]) (literal_exec [!_])
  rw [d] at s
  simp only [Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,not_lt,
    ← decide_not] at s
  refine s.pad ?_
  simp only [columns,bits_length,max_self,List.length_cons,List.length_nil]
  have := allot_min B (n+1)
  omega

def shiftWord := seq (pair (seq firstArg zeroLoop) (inputWord 0)) append

theorem Stored.shiftWord (h : Stored B B a f) (x y : ℕ) (hn : n ≤ B) :
    Exec Γ RAM.shiftWord (args n x y a)
      (string (List.replicate x false ++ bits n (f 0))) (26000*allot B (n+x+width x+1)) := by
  have d := zeroLoop_exec (Γ:=Γ) (code x)
  have s := IndexBits.zeros_cost (code x)
  rw [IndexBits.zeros_spec,code_read] at d
  rw [code_read] at s
  have e := ((firstArg_exec.seq d).pair (h.inputWord (Γ:=Γ) x y hn (by decide : 0 ≤ 2)))
  refine (e.seq (append_exec _ _)).pad ?_
  rw [List.length_replicate]
  have := code_short x
  have := allot_min B (n+x+width x+1)
  have := allot_mono (B:=B) (by omega : n+1 ≤ n+x+width x+1)
  omega

theorem read_shift (x : ℕ) (w : Word) :
    IndexBits.read (List.replicate x false ++ w) = 2^x * IndexBits.read w := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [List.replicate_succ,List.cons_append,IndexBits.read,ih,pow_succ',Bool.toNat_false,
      zero_add,mul_assoc]

end SU8.RAM
