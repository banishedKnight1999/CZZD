import SU8.BitSave

/-! A pair saves its input while evaluating the first child, exchanges the saved
input with the first result and restores the latter for allocation. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

def pushSaved (i : Bool) := op (.push .saved i) ▷ₛ op (.push .saved true)

def saveStep (i : Bool) := op (.pop .ptr) ▷ₛ call ▷ₛ op (.push .ptr i) ▷ₛ pushSaved i

def saveBody := test (.more .ptr) (choose (.bit .ptr) saveStep) (op (.push .saved false))
def save := recur saveBody

theorem pushSaved_exec (i : Bool) :
    Exec Γ (pushSaved i) ⟨t,w,x,s,k,u,f⟩ ⟨t,w,x,true::i::s,k,u,f⟩ 3 :=
  (Exec.op (.push .saved i)).seq (Exec.op (.push .saved true))

theorem save_exec (w : Word) :
    Exec Γ save ⟨t,w,x,s,k,u,f⟩ ⟨t,w,x,stash w s,k,u,f⟩ (12*w.length+3) := by
  induction w with
  | nil => exact (Exec.no rfl (Exec.op (.push .saved false))).recur
  | cons i w ih =>
    have o : Exec (saveBody::Γ) (saveStep i) ⟨t,i::w,x,s,k,u,f⟩
        ⟨t,i::w,x,stash (i::w) s,k,u,f⟩ (1+(12*w.length+3+(1+3+1)+1)+1) :=
      (Exec.op (.pop .ptr)).seq (ih.call.seq
        ((Exec.op (.push .ptr i)).seq (pushSaved_exec i)))
    refine (Exec.yes rfl (Exec.pick (t:=.bit .ptr) rfl o)).recur.pad ?_
    simp only [Test.fee,List.length_cons]
    omega

def exchangeStep (i : Bool) := op (.pop .ptr) ▷ₛ call ▷ₛ pushSaved i

def exchangeBody := test (.more .ptr) (choose (.bit .ptr) exchangeStep)
  (restore .ptr ▷ₛ op (.push .saved false))
def exchange := recur exchangeBody

theorem exchange_exec (w v : Word) :
    Exec Γ exchange ⟨t,w,x,stash v s,k,u,f⟩ ⟨t,v,x,stash w s,k,u,f⟩
      (10*w.length+12*v.length+7) := by
  induction w with
  | nil =>
    refine (Exec.no rfl ((restore_ptr _).seq (Exec.op (.push .saved false)))).recur.pad ?_
    simp only [Test.fee,Op.fee,List.length_nil];omega
  | cons i w ih =>
    have o : Exec (exchangeBody::Γ) (exchangeStep i) ⟨t,i::w,x,stash v s,k,u,f⟩
        ⟨t,v,x,stash (i::w) s,k,u,f⟩ (1+(10*w.length+12*v.length+7+3+1)+1) :=
      (Exec.op (.pop .ptr)).seq (ih.call.seq (pushSaved_exec i))
    refine (Exec.yes rfl (Exec.pick (t:=.bit .ptr) rfl o)).recur.pad ?_
    simp only [Test.fee,List.length_cons]
    omega

def reload := clear ▷ₛ restore .ptr

theorem reload_exec (w v : Word) :
    Exec Γ reload ⟨t,w,x,stash v s,k,u,f⟩ ⟨t,v,x,s,k,u,f⟩ (4*w.length+12*v.length+7) :=
  ((clear_exec _).seq (restore_ptr _)).pad (by omega)

end SU8.BitRAM
