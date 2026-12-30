import SU8.RAMEstimate

/-! A primitive instruction evaluates its three public arguments once. A reference
passes its argument and source bus to the previous level. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

variable {K : Type} {key : K → Cmd} {env : K → ℕ} {u v : Pattern K}
variable {D H : ℕ} {prev : ℕ → Built} {z : Built} {ctx : Data}
def argCode (key : K → Cmd) (i : Ix K) := seq left (expression key i)

def primitive (key : K → Cmd) (o : Tag) (n x y : Ix K) :=
  seq (pair (argCode key n) (pair (pair (argCode key x) (argCode key y)) right)) (atomCode o)

theorem primitive_bound (h : (m+53000)*width B ≤ D) (w u v : ℕ)
    (hx : x ≤ u) (hy : y ≤ v) :
    ((m+64)*w+2+((m+64)*u+2+((m+64)*v+2)+1+1+1)+1)+
      52000*allot B (n+x+y+1)+1 ≤ D*(n+(w+u+v+1)) := by
  have hp := width_pos B
  have em := Nat.le_mul_of_pos_right m hp
  have d : m+64 + 52000*width B ≤ D := by rw [add_mul] at h;omega
  have t := Nat.mul_le_mul_right (n+(w+u+v+1)) d
  have l := Nat.mul_le_mul_left (m+64) (show w+u+v+1 ≤ n+(w+u+v+1) by omega)
  have r := Nat.mul_le_mul_left (52000*width B) (by omega : n+x+y+1 ≤ n+(w+u+v+1))
  rw [add_mul] at t
  rw [mul_add,mul_one,mul_add,mul_add] at l
  rw [allot,← mul_assoc]
  omega

theorem Translates.primitive (o : Tag) (n x y : Ix K) :
    Translates m key r (.atom o n x y) (RAM.primitive key o n x y) := by
  refine ⟨m+53000,?_⟩
  intro Γ B D env prev ctx a f h e _ u t
  simp only [Pattern.run,weight,Sheet.fee] at t ⊢
  have xn := x.output env
  obtain ⟨b,c,v⟩ := u.atom (Γ:=Γ) o (n.eval env) (y.eval env) (xn.trans (by omega)) (by omega)
  have d := (e.argument (Γ:=Γ) (a:=a) n).pair
    (((e.argument x).pair (e.argument y)).pair Exec.snd)
  exact ⟨b,(d.seq c).pad (primitive_bound h _ _ _ xn (y.output env)),v⟩

def invoke (key : K → Cmd) (r : Cmd) (x : Ix K) :=
  seq (pair left (pair (argCode key x) right)) r

theorem Translates.again (x : Ix K) :
    Translates m key r (.again x) (invoke key r x) := by
  refine ⟨m+80,?_⟩
  intro Γ B D env prev ctx a f h e hv u t
  rw [Pattern.run,weight_extra] at t
  rw [Pattern.run,weight_extra]
  obtain ⟨b,c,v⟩ := hv (x.eval env) u (by omega)
  refine ⟨b,((Exec.fst.pair ((e.argument x).pair Exec.snd)).seq c).pad ?_,v⟩
  have l := major h
  have := Nat.mul_le_mul_right (x.cost env) (by omega : m+64 ≤ D)
  rw [mul_add,mul_add,mul_one]
  omega

theorem Translates.outer {key : Option K → Cmd}
    (h : Translates m (fun j => key (some j)) r u p) :
    Translates m key r (.outer u) p := by
  obtain ⟨H,w⟩ := h
  refine ⟨H,?_⟩
  intro Γ B D env prev ctx a f h e hv u' t
  rw [Pattern.run,weight_extra] at t
  rw [Pattern.run,weight_extra]
  obtain ⟨b,c,v⟩ := w (env:=fun j => env (some j)) h
    (fun G j => e G (some j)) hv u' (by omega)
  exact ⟨b,c.pad (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),v⟩

end SU8.RAM
