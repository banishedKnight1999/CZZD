import SU8.BitStorage
import SU8.BitAddress

/-! Writing a pointer scans its own bits once and pays for the binary location and
unary offset at every write. Allocation writes the two children of a new cell. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

def source (side : Bool) := if side then Tape.ptr else Tape.aux

def cursor (side : Bool) (t w v s : Word) (k : ℕ) (u : Memory) (f : Ports) : State :=
  if side then ⟨t,w,v,s,k,u,f⟩ else ⟨t,v,w,s,k,u,f⟩

def sendStep (side i : Bool) :=
  op (.store side i) ▷ₛ op (.pop (source side)) ▷ₛ op .next ▷ₛ call ▷ₛ op .back

def sendBody (side : Bool) :=
  test (.more (source side)) (choose (.bit (source side)) (sendStep side)) (op .idle)

def send (side : Bool) := recur (sendBody side)

theorem send_exec (side : Bool) (w : Word) :
    Exec Γ (send side) (cursor side t w v s k u f)
      (cursor side t [] v s k (plant t side w k u) f)
      ((2*(t.length+k+w.length)+32)*w.length+3) := by
  induction w generalizing k u with
  | nil => cases side <;> exact (Exec.no rfl (Exec.op .idle)).recur
  | cons i w ih =>
    let cost := (2*(t.length+(k+1)+w.length)+32)*w.length+3
    have d := ih (k:=k+1) (u:=put u t k side i)
    have e : Exec (sendBody side::Γ) (sendStep side i) (cursor side t (i::w) v s k u f)
        (cursor side t [] v s k (plant t side (i::w) k u) f)
        (2*(t.length+k+3)+(1+(1+(cost+1+1)+1)+1)+1) := by
      cases side <;> exact (Exec.op _).seq ((Exec.op _).seq
        ((Exec.op _).seq (d.call.seq (Exec.op _))))
    have h : Test.read (cursor side t (i::w) v s k u f) (.more (source side)) = true := by
      cases side <;> rfl
    have h' : Test.read (cursor side t (i::w) v s k u f) (.bit (source side)) = i := by
      cases side <;> rfl
    refine (Exec.yes h (Exec.pick h' e)).recur.pad ?_
    unfold cost
    simp only [Test.fee,List.length_cons]
    rw [show t.length+(k+1)+w.length = t.length+k+(w.length+1) by omega,
      Nat.mul_succ _ w.length]
    omega

def credit (B : ℕ) := (width B+1)*(width B+1)

theorem width_credit (B : ℕ) : width B+1 ≤ credit B := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem code_bound {n B : ℕ} (e : n ≤ B) : (code n).length ≤ width B :=
  (RAM.code_short _).trans (width_mono e)

theorem pay_access (ht : t.length ≤ width B) (hw : w.length ≤ width B) :
    (2*(t.length+0+w.length)+32)*(w.length+1) ≤ 32*credit B :=
  (Nat.mul_le_mul (show 2*(t.length+0+w.length)+32 ≤ 32*(width B+1) by omega)
    (Nat.add_le_add_right hw 1)).trans_eq (mul_assoc _ _ _)

theorem pay_send (ht : t.length ≤ width B) (hw : w.length ≤ width B) :
    (2*(t.length+0+w.length)+32)*w.length+3 ≤ 32*credit B := by
  have := pay_access ht hw
  rw [Nat.mul_succ _ w.length] at this;omega

def allocate := bump ▷ₛ send false ▷ₛ send true ▷ₛ copyCount

theorem allocate_exec (h : n+1 ≤ B) (hx : x.length ≤ width B) (hy : y.length ≤ width B) :
    Exec Γ allocate ⟨code n,y,x,s,0,u,f⟩
      ⟨code (n+1),code (n+1),[],s,0,link u (code (n+1)) x y,f⟩ (100*credit B) := by
  have hn := code_bound h
  have hm := code_bound (by omega : n ≤ B)
  have d := bump_exec (Γ:=Γ) (x:=x) (v:=y) (s:=s) (k:=0) (u:=u) (f:=f) (code n)
  rw [successor_code] at d
  refine (d.seq ((send_exec false x).seq
    ((send_exec true y).seq (copyCount_exec _)))).pad ?_
  have := pay_send hn hx
  have := pay_send hn hy
  have := width_credit B
  omega

end SU8.BitRAM
