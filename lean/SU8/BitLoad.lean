import SU8.BitSimulation

/-! The input is consumed once. A shared node represents true, zero represents
false, and each input bit creates one list cell. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

open RAM (Heap Holds Keeps Data Cmd)
variable {heap nxt : Heap} {A C : Data} {l h e : ℕ}

variable {P Q R : Cmd} {G : List Cmd} {X Y Z : Data}

def initialMem : Memory := allocMem blank 0 0 0

def contents : Word → Memory
  | [] => initialMem
  | i::w => allocMem (contents w) (RAM.load w).1.size i.toNat (RAM.load w).2

theorem input_model (w : Word) : Models (RAM.load w).1 (contents w) := by
  induction w with
  | nil => exact Models.empty.push 0 0
  | cons i w ih => exact ih.push i.toNat (RAM.load w).2

def io (w : Word) : Ports := ⟨w,[],[]⟩
def start (w : Word) : State := ⟨[],[],[],[],0,blank,io w⟩

def setBit (i : Bool) := if i then op (.push .aux true) else op .idle
def collectStep (i : Bool) := op (.pop .input) ▷ₛ call ▷ₛ setBit i ▷ₛ allocate
def collectBody := test (.more .input) (choose (.bit .input) collectStep) (op .idle)
def collect := recur collectBody

def waiting (w : Word) := state (RAM.load []).1 initialMem 0 [] (io w)
def loaded (w : Word) := state (RAM.load w).1 (contents w) (RAM.load w).2 [] (io [])

theorem setBit_exec (i : Bool) :
    Exec Γ (setBit i) ⟨t,w,[],s,k,u,f⟩ ⟨t,w,code i.toNat,s,k,u,f⟩ 1 := by
  cases i
  · rw [Bool.toNat_false,RAM.code_zero];exact Exec.op .idle
  rw [Bool.toNat_true,RAM.code_one];exact Exec.op _

theorem collect_exec (w : Word) (h : w.length+1 ≤ B) :
    Exec Γ collect (waiting w) (loaded w) (120*credit B*w.length+3) := by
  induction w with
  | nil => exact (Exec.no rfl (Exec.op .idle)).recur.pad (by simp [Test.fee,Op.fee])
  | cons i w ih =>
    rw [List.length_cons] at h
    have size := (RAM.load_spec w).1
    have g := (RAM.load_spec w).2.2.bound
    have hl : i.toNat ≤ (RAM.load w).1.size := by have := IndexBits.bit_le i;omega
    have e := alloc_exec (Γ:=collectBody::Γ) (s:=[]) (f:=io []) (u:=contents w)
      (by omega : (RAM.load w).1.size+1 ≤ B) _ _ hl g
    have v : Exec (collectBody::Γ) (collectStep i) (waiting (i::w)) (loaded (i::w))
        (1+(120*credit B*w.length+3+(1+100*credit B+1)+1)+1) :=
      (Exec.op (.pop .input)).seq ((ih (by omega)).call.seq ((setBit_exec i).seq e))
    refine (Exec.yes rfl (Exec.pick (t:=.bit .input) rfl v)).recur.pad ?_
    have := width_credit B
    simp only [Test.fee,List.length_cons,Nat.mul_succ];omega

def loadInput := allocate ▷ₛ clear ▷ₛ collect

theorem loadInput_exec (w : Word) (h : w.length+1 ≤ B) :
    Exec Γ loadInput (start w) (loaded w) (128*credit B*(w.length+1)) := by
  have e := alloc_exec (Γ:=Γ) (u:=blank) (s:=[]) (f:=io w) (heap:=#[])
    (by simp;omega : _ ≤ B) 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have d : Exec Γ allocate (start w) (state (RAM.load []).1 initialMem 1 [] (io w))
      (100*credit B) := by
    rw [Array.size_empty,RAM.code_zero] at e
    exact e
  have t : Exec Γ clear (state (RAM.load []).1 initialMem 1 [] (io w)) (waiting w) 7 := by
    rw [waiting,state,state,RAM.code_zero,RAM.code_one]
    exact clear_exec [true]
  refine (d.seq (t.seq (collect_exec w h))).pad ?_
  rw [Nat.mul_succ]
  simp only [mul_assoc]
  have := width_credit B;omega

end SU8.BitRAM
