import SU8.SheetCharge

/-! Composition rules for the finite generator. All widths, row numbers and shifts
are themselves computed by index expressions. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Gen.pipe (p : Gen s f) (q : Gen s g) : Gen s (fun i => .pipe (f i) (g i)) := by
  obtain ⟨x,A,h,v⟩ := p
  obtain ⟨y,B,l,w⟩ := q
  refine ⟨.pipe x y,_,(h.add l).add (Light.lit 1),fun i u r e => ?_⟩
  rw [Pattern.run]
  exact (v i u r e).pipe (w i u r e) (t:=u+(A (s.size i)+B (s.size i)))
    (by omega) (by omega) (by omega)

theorem Gen.cat (n : Num s a) (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => .cat (a i) (f i) (g i)) := by
  obtain ⟨x,A,h,v⟩ := p
  obtain ⟨y,B,l,w⟩ := q
  obtain ⟨z,j,C,b,c⟩ := n.code
  refine ⟨.cat z x y,_,((h.add l).add b).add (Light.lit 1),fun i u r e => ?_⟩
  have m := c i
  rw [Pattern.run,j]
  exact (v i u r e).cat (w i u r e) (t:=u+(A (s.size i)+B (s.size i)))
    (by omega) (by omega) (by dsimp at m ⊢;omega)

theorem Gen.unit (o : Tag) (p : Num s a) (q : Num s b) (u : Num s c) :
    Gen s (fun i => .unit (o.op (a i) (b i) (c i))) := by
  obtain ⟨x,g,l⟩ := p.code
  obtain ⟨y,j,r⟩ := q.code
  obtain ⟨z,h,t⟩ := u.code
  obtain ⟨A,e,v⟩ := ((l.add r).add t).add (Cheap.lit s 1)
  refine ⟨.atom o x y z,A,e,fun i k _ _ => ?_⟩
  rw [Pattern.run,g,j,h]
  exact ⟨rfl,(v i).trans ((Nat.le_add_left _ k).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))⟩

theorem Gen.const (u : Num s w) (v : Wide s w a) :
    Gen s (fun i => Board.const (w i) (a i)) := by
  obtain ⟨x,h,A,q,r⟩ := u.code
  obtain ⟨y,B,p,e,d⟩ := v
  refine ⟨.atom .lit x y (.lit 0),_,(q.add p).add (Light.lit 4),fun i k _ _ => ?_⟩
  rw [Pattern.run,h,e]
  refine ⟨rfl,?_⟩
  change x.cost (s.env i) + y.cost (s.env i) + (width 0 + 1)+1 ≤
    (k+(A (s.size i)+B (s.size i)+4))*((w i+1)+1)
  have a₁ : x.cost (s.env i) ≤ A (s.size i) := r i
  have a₂ := d i
  rw [show width 0 = 1 by simp [width]]
  nlinarith

theorem Gen.copy (u : Num s w) (v : Num s a) (p : Num s b) :
    Gen s (fun i => extract (w i) (a i) (b i)) := Gen.unit .copy u v p

theorem Gen.grab (u : Num s w) (v : Num s a) :
    Gen s (fun i => Board.grab (w i) (a i)) :=
  Gen.unit .copy u v (Num.lit s 0)

theorem Gen.fixed (u : Num s w) (v : Num s a) :
    Gen s (fun i => Board.const (w i) (a i)) := Gen.const u (v.wide _)

end SU8.Generator
