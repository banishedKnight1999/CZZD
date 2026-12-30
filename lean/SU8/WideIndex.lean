import SU8.IndexOps

/-! Masks and powers in word literals may be long. They are charged in proportion to
the width of the emitted word. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
def Wide (s : World) (w a : Amount s) :=
  ∃ e : Ix s.Key, ∃ A, Light A ∧
    (∀ i, e.eval (s.env i) = a i) ∧
    ∀ i, e.cost (s.env i) ≤ A (s.size i)*(w i+1)

theorem Num.wide (p : Num s a) (w : Amount s) : Wide s w a := by
  obtain ⟨e,h,A,l,u⟩ := p.code
  exact ⟨e,A,l,h,fun i => (u i).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩

theorem Wide.congr (h : Wide s w a) (u : ∀ i, a i = b i) : Wide s w b :=
  funext u ▸ h

theorem Wide.pow (p : Num s a) (u : ∀ i, a i ≤ 32*(w i+1)) :
    Wide s w (fun i => 2^a i) := by
  obtain ⟨e,h,A,l,t⟩ := p.code
  refine ⟨.bin .exponent e (.lit 0),_,((Light.lit 65).mul l).add (Light.lit 3000),
    fun i => by rw [Ix.eval,Arith.val,h],fun i => ?_⟩
  have k := Ix.output (s.env i) e
  have m : e.cost (s.env i) ≤ A (s.size i) := t i
  have r : A (s.size i) ≤ A (s.size i)*(w i+1) := Nat.le_mul_of_pos_right (A (s.size i)) (Nat.succ_pos (w i))
  have g := u i
  rw [Ix.cost,Ix.cost,Ix.eval,Arith.cost,volume,Arith.val]
  have d : width (2^e.eval (s.env i)) = e.eval (s.env i)+1 := by
    rw [width,Nat.log_pow (by decide)]
  rw [d,show width 0 = 1 by simp [width],add_mul,mul_assoc]
  rw [← h] at g
  omega

theorem Wide.both (p : Wide s w a) (q : Wide s w b) (o : Arith)
    (e : o = .plus ∨ o = .minus) : Wide s w (fun i => o.val (a i) (b i)) := by
  obtain ⟨u,A,pa,h,g⟩ := p
  obtain ⟨v,B,pb,j,k⟩ := q
  refine ⟨.bin o u v,_,((Light.lit 130).mul (pa.add pb)).add (Light.lit 200),
    fun i => by rw [Ix.eval,h,j],fun i => ?_⟩
  have l := Ix.output (s.env i) u
  have r := Ix.output (s.env i) v
  have x := g i
  have y := k i
  rw [Ix.cost,add_mul,mul_assoc,add_mul]
  rcases e with rfl|rfl
  · have := width_sum (u.eval (s.env i)) (v.eval (s.env i))
    rw [Arith.cost,volume,Arith.val]
    omega
  have := width_mono (Nat.sub_le (u.eval (s.env i)) (v.eval (s.env i)))
  rw [Arith.cost,volume,Arith.val]
  omega

theorem Wide.add (p : Wide s w a) (q : Wide s w b) : Wide s w (fun i => a i+b i) :=
  p.both q .plus (Or.inl rfl)

theorem Wide.sub (p : Wide s w a) (q : Wide s w b) : Wide s w (fun i => a i-b i) :=
  p.both q .minus (Or.inr rfl)

end SU8.Generator
