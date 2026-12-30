import SU8.BitMeter

/-! A saved pointer has a one before each bit and a final zero. Saving, restoring
and exchanging pointers scan exactly one delimited string at a time. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

def stash : Word → Word → Word
  | [],s => false::s
  | i::w,s => true::i::stash w s

def clear := recur (test (.more .ptr) (op (.pop .ptr) ▷ₛ call) (op .idle))

theorem clear_exec (w : Word) :
    Exec Γ clear ⟨t,w,x,s,k,u,f⟩ ⟨t,[],x,s,k,u,f⟩ (4*w.length+3) := by
  induction w with
  | nil => exact (Exec.no rfl (Exec.op .idle)).recur
  | cons i w ih =>
    refine (Exec.yes rfl ((Exec.op (.pop .ptr)).seq ih.call)).recur.pad ?_
    simp only [Test.fee,Op.fee,List.length_cons]
    omega

def restoreBody (r : Tape) := test (.bit .saved)
  (op (.pop .saved) ▷ₛ choose (.bit .saved) fun i =>
    op (.pop .saved) ▷ₛ call ▷ₛ op (.push r i))
  (op (.pop .saved))

def restore (r : Tape) := recur (restoreBody r)

theorem restore_ptr (w : Word) :
    Exec Γ (restore .ptr) ⟨t,[],x,stash w s,k,u,f⟩ ⟨t,w,x,s,k,u,f⟩ (12*w.length+3) := by
  induction w with
  | nil => exact (Exec.no rfl (Exec.op (.pop .saved))).recur
  | cons i w ih =>
    let body := fun j => op (.pop .saved) ▷ₛ call ▷ₛ op (.push .ptr j)
    have o : Exec (restoreBody .ptr::Γ) (body i) ⟨t,[],x,i::stash w s,k,u,f⟩
        ⟨t,i::w,x,s,k,u,f⟩ (1+(12*w.length+3+1+1)+1) :=
      (Exec.op (.pop .saved)).seq (ih.call.seq (Exec.op (.push .ptr i)))
    refine (Exec.yes rfl ((Exec.op (.pop .saved)).seq
      (Exec.pick (t:=.bit .saved) rfl o))).recur.pad ?_
    simp only [Test.fee,Op.fee,List.length_cons]
    omega

theorem restore_aux (w : Word) :
    Exec Γ (restore .aux) ⟨t,x,[],stash w s,k,u,f⟩ ⟨t,x,w,s,k,u,f⟩ (12*w.length+3) := by
  induction w with
  | nil => exact (Exec.no rfl (Exec.op (.pop .saved))).recur
  | cons i w ih =>
    let body := fun j => op (.pop .saved) ▷ₛ call ▷ₛ op (.push .aux j)
    have o : Exec (restoreBody .aux::Γ) (body i) ⟨t,x,[],i::stash w s,k,u,f⟩
        ⟨t,x,i::w,s,k,u,f⟩ (1+(12*w.length+3+1+1)+1) :=
      (Exec.op (.pop .saved)).seq (ih.call.seq (Exec.op (.push .aux i)))
    refine (Exec.yes rfl ((Exec.op (.pop .saved)).seq
      (Exec.pick (t:=.bit .saved) rfl o))).recur.pad ?_
    simp only [Test.fee,Op.fee,List.length_cons]
    omega

end SU8.BitRAM
