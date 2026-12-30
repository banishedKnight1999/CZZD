import SU8.PiecewiseField

/-! A free real coordinate may enter the arithmetic and
the tests on a domain. Every resulting Boolean test is still a
combination of univariate polynomial signs. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}

theorem div_positive (x y : ℝ) : 0 < x/y ↔ 0 < x*y := by
  by_cases a : y = 0
  · simp [a]
  rw [← mul_pos_iff_of_pos_right (mul_self_pos.mpr a),← mul_assoc,div_mul_cancel₀ x a]

theorem Piece.positive (h : Piece F l) : Condition F (fun w => 0 < l w) := by
  induction h with
  | fraction a b =>
    apply (a.mul b).posAt.congr
    intro w
    simp only [val,eval_mul,div_positive]
  | @choose p _ _ _ e _ _ a b =>
    apply ((e.and a).or (e.not.and b)).congr
    intro w;by_cases t : p w <;> simp [t]

theorem Piece.sign (h : Piece F l) : Piece F (fun w => sgn (l w)) := by
  apply (Piece.choose h.positive (Piece.pull (Reg.one F))
    (Piece.choose h.neg.positive (Piece.pull (Reg.one F).neg) (Piece.pull (Reg.zero F)))).congr
  intro w
  simp only [sgn,neg_pos]

def Domain.extend (F : Domain D) : Domain (D × ℝ) where
  run := Piece F
  zero := Piece.pull (Reg.zero F)
  one := Piece.pull (Reg.one F)
  add := Piece.add
  neg := Piece.neg
  mul := Piece.mul
  inv := Piece.inv
  sign := Piece.sign

theorem Reg.pull (a : Reg F f) : Reg F.extend (fun w => f w.1) := Piece.pull a

theorem Test.pull (a : Test F u) : Test F.extend (fun w => u w.1) := a.asReal.pull

theorem Reg.coordinate (F : Domain D) : Reg F.extend (fun w => w.2) :=
  (Piece.polynomial (Form.variable F)).congr fun _ => eval_X

theorem Test.condition (a : Test F.extend P) : Condition F P := by
  have e : Piece F (fun w => bit (P w)) := a
  apply e.positive.congr
  intro w;by_cases t : P w <;> simp [bit,t]

theorem Condition.test (a : Condition F P) : Test F.extend P :=
  Piece.choose a (Piece.pull (Reg.one F)) (Piece.pull (Reg.zero F))

end SU8.SignTable
