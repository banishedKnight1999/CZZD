import SU8.BitHeap
import SU8.BitRead

/-! Each pointer instruction expands to a finite program on bit stacks. No operand
bound or RAM capacity appears in the generated code. -/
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

def lower : Cmd → Code
  | .src => op .idle
  | .nil => clear
  | .left => fetch false
  | .right => fetch true
  | .seq p q => lower p ▷ₛ lower q
  | .pair p q => save ▷ₛ lower p ▷ₛ exchange ▷ₛ lower q ▷ₛ restore .aux ▷ₛ allocate
  | .branch p q r =>
    save ▷ₛ lower p ▷ₛ test (.more .ptr) (reload ▷ₛ lower q) (reload ▷ₛ lower r)
  | .recur p => recur (lower p)
  | .call => call
  | .up p => up (lower p)

def state (heap : Heap) (u : Memory) (l : ℕ) (s : Word) (f : Ports) : State :=
  ⟨code heap.size,code l,[],s,0,u,f⟩

theorem ptr_short (d : Holds heap l A) (h : heap.size ≤ B) : (code l).length ≤ width B :=
  code_bound (d.bound.trans h)

theorem read_left (g : Models heap u) (d : Holds heap l A) (h : heap.size ≤ B) :
    Exec Γ (fetch false) (state heap u l s f)
      (state heap u (RAM.fetch heap l).1 s f) (36*credit B) :=
  (g.left l d.bound).at_zero (ptr_short d h) (ptr_short d.fetch_left h)

theorem read_right (g : Models heap u) (d : Holds heap l A) (h : heap.size ≤ B) :
    Exec Γ (fetch true) (state heap u l s f)
      (state heap u (RAM.fetch heap l).2 s f) (36*credit B) :=
  (g.right l d.bound).at_zero (ptr_short d h) (ptr_short d.fetch_right h)

theorem alloc_exec (e : heap.size+1 ≤ B) (x y : ℕ) (a : x ≤ heap.size) (b : y ≤ heap.size) :
    Exec Γ allocate ⟨code heap.size,code y,code x,s,0,u,f⟩
      (state (heap.push (x,y)) (allocMem u heap.size x y) (heap.size+1) s f)
      (100*credit B) := by
  rw [state,Array.size_push]
  exact allocate_exec e (code_bound (by omega)) (code_bound (by omega))

def Simulates (G : List Cmd) (P : Cmd) (A C : Data) (m : ℕ) :=
  ∀ {B heap u l}, Holds heap l A → Models heap u → heap.size + m ≤ B →
  ∃ nxt v k, Keeps heap nxt ∧ Models nxt v ∧ Holds nxt k C ∧ nxt.size ≤ heap.size+m ∧
    ∀ s f, Exec (G.map lower) (lower P) (state heap u l s f) (state nxt v k s f)
      (256*credit B*m)

theorem Simulates.seq (l : Simulates G P A X m) (r : Simulates G Q X C n) :
    Simulates G (.seq P Q) A C (m+n+1) := by
  intro B h u x d g a
  obtain ⟨w,t,y,j,f,i,k,s⟩ := l d g (by omega : h.size+m ≤ B)
  obtain ⟨z,o,b,c,q,e,v,r⟩ := r i f (by omega : w.size+n ≤ B)
  refine ⟨_,_,_,j.trans c,q,e,by omega,fun S F => ((s S F).seq (r S F)).pad ?_⟩
  simp only [mul_add,mul_one]
  have := width_credit B;omega

theorem Simulates.pair (l : Simulates G P A X m) (r : Simulates G Q A Y n) :
    Simulates G (.pair P Q) A (.node X Y) (m+n+1) := by
  intro B h u x d g a
  obtain ⟨w,t,y,j,f,i,k,s⟩ := l d g (by omega : h.size+m ≤ B)
  obtain ⟨z,o,b,c,q,e,v,r⟩ := r (d.keep j) f (by omega : w.size+n ≤ B)
  refine ⟨_,_,_,(j.trans c).trans (.push _ _),q.push y b,(i.keep c).alloc e,
    by rw [Array.size_push];omega,fun S F => ?_⟩
  have a' := alloc_exec (Γ:=G.map lower) (u:=o) (s:=S) (f:=F)
    (by omega : z.size+1 ≤ B) y b (i.keep c).bound e.bound
  refine ((save_exec (code x)).seq ((s _ F).seq ((exchange_exec (code y) (code x)).seq
    ((r _ F).seq ((restore_aux (code y)).seq a'))))).pad ?_
  have := ptr_short d (by omega : h.size ≤ B)
  have := ptr_short i (by omega : w.size ≤ B)
  have := width_credit B
  simp only [mul_add,mul_one];omega

end SU8.BitRAM
