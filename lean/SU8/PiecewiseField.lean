import SU8.SignSpan

/-! Piecewise quotients adjoin one real variable. Both
branches of division by zero are accounted for, with the total
field convention on the zero denominator. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}

inductive Piece (F : Domain D) : ((D × ℝ) → ℝ) → Prop
  | fraction {a b} (ha : Form F a) (hb : Form F b) :
      Piece F (fun w => val a w / val b w)
  | choose {P l k} [∀ w, Decidable (P w)] (h : Condition F P)
      (a : Piece F l) (b : Piece F k) : Piece F (fun w => if P w then l w else k w)

theorem Piece.congr (h : Piece F l) (e : ∀ w, l w = k w) : Piece F k := funext e ▸ h

theorem Piece.polynomial (ha : Form F a) : Piece F (val a) :=
  (Piece.fraction ha (Form.one F)).congr fun w => by simp [val]

theorem Piece.pull (hf : Reg F f) : Piece F (fun w => f w.1) :=
  (Piece.polynomial (Form.const hf)).congr fun w => by simp [val]

theorem Piece.map {o : ℝ → ℝ} (h : Piece F l)
    (g : ∀ a b, Form F a → Form F b → Piece F (fun w => o (val a w / val b w))) :
    Piece F (fun w => o (l w)) := by
  induction h with
  | fraction a b => exact g _ _ a b
  | choose p _ _ x y => exact (Piece.choose p x y).congr fun w => by dsimp only;split <;> rfl

theorem Piece.map₂ {o : ℝ → ℝ → ℝ} (h : Piece F l) (t : Piece F k)
    (g : ∀ a b c e, Form F a → Form F b → Form F c → Form F e →
      Piece F (fun w => o (val a w / val b w) (val c w / val e w))) :
    Piece F (fun w => o (l w) (k w)) := by
  induction h with
  | fraction a b =>
    induction t with
    | fraction c e => exact g _ _ _ _ a b c e
    | choose p _ _ x y => exact (Piece.choose p x y).congr fun w => by dsimp only;split <;> rfl
  | choose p _ _ x y => exact (Piece.choose p x y).congr fun w => by dsimp only;split <;> rfl

theorem Piece.add (h : Piece F l) (t : Piece F k) : Piece F (fun w => l w+k w) := by
  apply h.map₂ (o:=(· + ·)) t
  intro a b c e ha hb hc he
  apply (Piece.choose hb.nonzeroAt
    (Piece.choose he.nonzeroAt
      (Piece.fraction ((ha.mul he).add (hc.mul hb)) (hb.mul he))
      (Piece.fraction ha hb)) (Piece.fraction hc he)).congr
  intro w
  simp only [val,eval_mul,eval_add]
  split
  next n =>
    split
    next m => field_simp
    next m => simp [not_ne_iff.mp m]
  next n => simp [not_ne_iff.mp n]

theorem Piece.mul (h : Piece F l) (t : Piece F k) : Piece F (fun w => l w*k w) := by
  apply h.map₂ (o:=(· * ·)) t
  intro a b c e ha hb hc he
  apply (Piece.fraction (ha.mul hc) (hb.mul he)).congr
  intro w; simp only [val,eval_mul,div_mul_div_comm]

theorem Piece.neg (h : Piece F l) : Piece F (fun w => -l w) := by
  apply h.map (o:=Neg.neg)
  intro a b ha hb
  exact (Piece.fraction ha.neg hb).congr fun _ => by simp only [val,eval_neg,neg_div]

theorem Piece.inv (h : Piece F l) : Piece F (fun w => (l w)⁻¹) := by
  apply h.map (o:=Inv.inv)
  intro a b ha hb
  exact (Piece.fraction hb ha).congr fun _ => by simp only [inv_div]

end SU8.SignTable
