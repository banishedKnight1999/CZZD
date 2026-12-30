import SU8.BitWrite
import SU8.BitExchange

/-! Reading a child address stops at the first blank offset. Each binary digit is
restored on the return path. The linked node is not unfolded. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

def fetchStep (b : Bool) := op .next ▷ₛ call ▷ₛ op .back ▷ₛ op (.push .ptr b)
def fetchBody (side : Bool) := test (.marked side) (choose (.value side) fetchStep) clear
def fetch (side : Bool) := recur (fetchBody side)

theorem Reads.fetch (h : Reads u w side k v) :
    Exec Γ (BitRAM.fetch side) ⟨t,w,x,s,k,u,f⟩ ⟨t,v,x,s,k,u,f⟩
      ((2*(w.length+k+v.length)+32)*(v.length+1)+4*w.length) := by
  induction v generalizing k with
  | nil =>
    have e : Test.read ⟨t,w,x,s,k,u,f⟩ (.marked side) = false := by
      simp only [Test.read,show u w k side = none from h 0]
      rfl
    refine (Exec.no e (clear_exec _)).recur.pad ?_
    simp only [Test.fee,List.length_nil,mul_one];omega
  | cons i v ih =>
    have e : Test.read ⟨t,w,x,s,k,u,f⟩ (.marked side) = true := by
      simp only [Test.read,h.head];rfl
    have g : Test.read ⟨t,w,x,s,k,u,f⟩ (.value side) = i := by
      simp only [Test.read,h.head];rfl
    let fee := (2*(w.length+(k+1)+v.length)+32)*(v.length+1)+4*w.length
    have d : Exec (fetchBody side::Γ) (fetchStep i)
        ⟨t,w,x,s,k,u,f⟩ ⟨t,i::v,x,s,k,u,f⟩ (1+(fee+(1+1+1)+1)+1) :=
      (Exec.op .next).seq ((ih h.tail).call.seq ((Exec.op .back).seq (Exec.op (.push .ptr i))))
    refine (Exec.yes e (Exec.pick g d)).recur.pad ?_
    simp only [Test.fee,List.length_cons,fee]
    rw [show w.length+(k+1)+v.length=w.length+k+(v.length+1) by omega,
      Nat.mul_succ _ (v.length+1)]
    omega

theorem Reads.at_zero (h : Reads u w side 0 v) (hw : w.length ≤ width B)
    (hv : v.length ≤ width B) :
    Exec Γ (BitRAM.fetch side) ⟨t,w,x,s,0,u,f⟩ ⟨t,v,x,s,0,u,f⟩ (36*credit B) :=
  h.fetch.pad (by have := pay_access hw hv;have := width_credit B;omega)

end SU8.BitRAM
