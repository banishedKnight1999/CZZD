import SU8.BitMeter

/-! The last allocated address is a little-endian binary counter. Its successor
propagates a carry and has the unique normalized representation of the new address.
-/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

open IndexBits (read Canonical)

def successor : Word → Word
  | [] => [true]
  | false::w => true::w
  | true::w => false::successor w

theorem successor_read (w : Word) : read (successor w) = read w+1 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp only [successor,IndexBits.read,ih,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem successor_length (w : Word) :
    (successor w).length ≤ w.length+1 ∧
    ((successor w).length ≤ w.length ∨ 2^w.length ≤ read w+1) := by
  induction w with
  | nil => decide
  | cons i w ih =>
    cases i <;> simp only [successor,IndexBits.read,Bool.toNat_true,Bool.toNat_false,
      List.length_cons,pow_succ] <;> omega

theorem successor_code (n : ℕ) : successor (code n) = code (n+1) := by
  apply RAM.canonical_code
  have t := (IndexBits.code_spec n).2
  have h : read (successor (code n)) = n+1 := by rw [successor_read,RAM.code_read]
  refine ⟨h,Or.inr ?_⟩
  obtain ⟨m,e|e⟩ := successor_length (code n)
  · rcases t with z|z
    · rw [z];decide
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right e 1)).trans
      (by rw [h];rw [RAM.code_read] at z;omega)
  rw [successor_read]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans e

def bump := recur (test (.more .total)
  (test (.bit .total)
    (op (.pop .total) ▷ₛ call ▷ₛ op (.push .total false))
    (op (.pop .total) ▷ₛ op (.push .total true)))
  (op (.push .total true)))

theorem bump_exec (w : Word) :
    Exec Γ bump ⟨w,v,x,s,k,u,f⟩ ⟨successor w,v,x,s,k,u,f⟩ (8*w.length+3) := by
  induction w with
  | nil => exact (Exec.no rfl (Exec.op (.push .total true))).recur
  | cons i w ih =>
    cases i
    · refine (Exec.yes rfl (Exec.no rfl
        ((Exec.op (.pop .total)).seq (Exec.op (.push .total true))))).recur.pad ?_
      simp only [Test.fee,Op.fee,List.length_cons];omega
    refine (Exec.yes rfl (Exec.yes rfl
      ((Exec.op (.pop .total)).seq (ih.call.seq (Exec.op (.push .total false)))))).recur.pad ?_
    simp only [Test.fee,Op.fee,List.length_cons];omega

def copyStep (i : Bool) :=
  op (.pop .total) ▷ₛ call ▷ₛ op (.push .total i) ▷ₛ op (.push .ptr i)
def copyBody := test (.more .total) (choose (.bit .total) copyStep) (op .idle)
def copyCount := recur copyBody

theorem copyCount_exec (w : Word) :
    Exec Γ copyCount ⟨w,[],x,s,k,u,f⟩ ⟨w,w,x,s,k,u,f⟩ (10*w.length+3) := by
  induction w with
  | nil => exact (Exec.no rfl (Exec.op .idle)).recur
  | cons i w ih =>
    have e : Exec (copyBody::Γ) (copyStep i) ⟨i::w,[],x,s,k,u,f⟩
        ⟨i::w,i::w,x,s,k,u,f⟩ (1+(10*w.length+3+(1+1+1)+1)+1) :=
      (Exec.op (.pop .total)).seq (ih.call.seq
        ((Exec.op (.push .total i)).seq (Exec.op (.push .ptr i))))
    refine (Exec.yes rfl (Exec.pick (t:=.bit .total) rfl e)).recur.pad ?_
    simp only [Test.fee,List.length_cons];omega

end SU8.BitRAM
