import SU8.RAMPrimitives

/-! Concatenation copies exactly its left prefix. Feeding a result into the next
computation requires two pointers. Selection evaluates only the chosen branch. -/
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
def concatenate (s p q : Cmd) := seq (pair s (pair p q)) mergeRows

theorem Delivers.cat {w : Built} (l : Delivers Γ B p a z f m)
    (r : Delivers Γ B q a w f k) (t : Exec Γ h a (number n) j)
    (e : weight (Built.cat n z w x) ≤ B) :
    Delivers Γ B (concatenate h p q) a (Built.cat n z w x) f
      (j+(m+k+1)+1+5000*width B*(n+1)+1) := by
  rw [weight_cat] at e
  obtain ⟨b,u,v⟩ := l
  obtain ⟨c,d,g⟩ := r
  obtain ⟨b',u',v'⟩ := v.merge (Γ:=Γ) (n:=n) g (out_bound (by omega))
    (by unfold weight at e;omega)
  refine ⟨b',(t.pair (u.pair d)).seq u',v'.pad ?_⟩
  simp only [Built.cat,Sheet.fee];omega

theorem Translates.cat (x : Ix K)
    (l : Translates m key r u p) (t : Translates m key r v q) :
    Translates m key r (.cat x u v) (concatenate (argCode key x) p q) := by
  obtain ⟨L,leftH⟩ := l
  obtain ⟨R,rightH⟩ := t
  refine ⟨L+R+m+11000,?_⟩
  intro Γ B D env prev ctx a f h e hv u' s
  rw [Pattern.run] at s ⊢
  have b := s
  rw [weight_cat] at b
  have l := leftH (minor h (by omega)) e hv u' (by omega)
  have t := rightH (minor h (by omega)) e hv u' (by omega)
  refine (l.cat t (e.argument x) s).pad ?_
  have hl := major h
  have := Nat.mul_le_mul_right (x.cost env) (by omega : m+64 ≤ D)
  have d := minor h (by omega : 11000 ≤ L+R+m+11000)
  have i := Nat.mul_le_mul_right (max 1 (x.eval env)) d
  have i' := Nat.mul_le_mul_left (11000*width B)
    (by omega : x.eval env+1 ≤ 2*max 1 (x.eval env))
  rw [weight_cat]
  simp only [mul_add D,mul_one]
  rw [mul_left_comm] at i'
  simp only [mul_assoc] at i' i ⊢
  omega

def feed (p q : Cmd) := seq (pair left p) q

theorem Translates.pipe (l : Translates m key r u p) (t : Translates m key r v q) :
    Translates m key r (.pipe u v) (feed p q) := by
  obtain ⟨L,leftH⟩ := l
  obtain ⟨R,rightH⟩ := t
  refine ⟨L+R+2,?_⟩
  intro Γ B D env prev ctx a f h e hv u' s
  rw [Pattern.run,weight_pipe] at s ⊢
  obtain ⟨b,d,o⟩ := leftH (minor h (by omega)) e hv u' (by omega)
  obtain ⟨c,w,r'⟩ := rightH (minor h (by omega)) e hv (o.pad (out_bound (by omega))) (by omega)
  refine ⟨c,((Exec.fst.pair d).seq w).pad ?_,r'.pad (by simp [Built.pipe,Sheet.fee];omega)⟩
  have := major h
  simp only [mul_add]
  omega

def decideCode (key : K → Cmd) (x y : Ix K) (p q : Cmd) :=
  branch (seq left (precedes key x y)) p q

theorem Translates.branch (x y : Ix K)
    (l : Translates m key r u p) (t : Translates m key r v q) :
    Translates m key r (.branch x y u v) (decideCode key x y p q) := by
  obtain ⟨L,leftH⟩ := l
  obtain ⟨R,rightH⟩ := t
  refine ⟨L+R+m+260,?_⟩
  intro Γ B D env prev ctx a f h e hv u' s
  rw [Pattern.run,weight_extra] at s ⊢
  have test := (e.precedes (Γ:=Γ) x y).toLeft (c:=a)
  have l := major h
  have g := Nat.mul_le_mul_right (x.cost env+y.cost env+1) (by omega : m+260 ≤ D)
  rw [add_mul] at g
  have := Nat.le_mul_of_pos_right 4 (Nat.succ_pos (x.cost env+y.cost env))
  unfold decideCode
  by_cases d : x.eval env < y.eval env
  · rw [if_pos d] at s ⊢
    rw [decide_eq_true d] at test
    obtain ⟨b,k,o⟩ := leftH (minor h (by omega)) e hv u' (by omega)
    refine ⟨b,(test.yes k).pad ?_,o⟩
    simp only [add_mul,mul_add,mul_one,mul_left_comm D 2] at *
    omega
  rw [if_neg d] at s ⊢
  rw [decide_eq_false d] at test
  obtain ⟨b,k,o⟩ := rightH (minor h (by omega)) e hv u' (by omega)
  refine ⟨b,(test.no k).pad ?_,o⟩
  simp only [add_mul,mul_add,mul_one,mul_left_comm D 2] at *
  omega

end SU8.RAM
