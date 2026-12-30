import SU8.SignDivision

/-! The signs of polynomial values span the indicators of
all Boolean combinations of polynomial equalities and inequalities.
Products stay in this span. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}

def val (a : D → ℝ[X]) (w : D × ℝ) := (a w.1).eval w.2

inductive Signs (F : Domain D) : ((D × ℝ) → ℝ) → Prop
  | basic {a} (ha : Form F a) : Signs F (fun w => sgn (val a w))
  | scale {l f} (hf : Reg F f) (hl : Signs F l) : Signs F (fun w => f w.1*l w)
  | add {l k} (hl : Signs F l) (hk : Signs F k) : Signs F (fun w => l w+k w)

theorem Signs.congr (h : Signs F l) (e : ∀ w, l w = k w) : Signs F k := funext e ▸ h

theorem Signs.mul_basic (h : Signs F l) (t : Form F a) :
    Signs F (fun w => l w*sgn (val a w)) := by
  induction h with
  | basic b => exact (Signs.basic (b.mul t)).congr fun _ => by simp only [val,eval_mul,times]
  | scale b _ ih => exact (ih.scale b).congr fun _ => (mul_assoc _ _ _).symm
  | add _ _ i j => exact (i.add j).congr fun _ => (add_mul _ _ _).symm

theorem Signs.mul (h : Signs F l) (t : Signs F k) : Signs F (fun w => l w*k w) := by
  induction t with
  | basic b => exact h.mul_basic b
  | scale b _ ih => exact (ih.scale b).congr fun _ => mul_left_comm _ _ _
  | add _ _ i j => exact (i.add j).congr fun _ => (mul_add _ _ _).symm

theorem Signs.sub (h : Signs F l) (t : Signs F k) : Signs F (fun w => l w-k w) :=
  (h.add (t.scale (Reg.one F).neg)).congr fun _ => by ring

theorem Signs.one (F : Domain D) : Signs F (fun _ => 1) := by
  simpa [val] using Signs.basic (Form.one F)

theorem Signs.sum (h : Signs F l) (t : Form F a) :
    Reg F (fun d => ∑ x ∈ (a d).roots.toFinset, l (d,x)) := by
  induction h with
  | basic b => exact t.query b
  | scale b _ ih => exact (b.mul ih).congr fun _ => Finset.mul_sum _ _ _
  | add _ _ i j => exact (i.add j).congr fun _ => Finset.sum_add_distrib.symm

def Condition (F : Domain D) (P : (D × ℝ) → Prop) := Signs F (fun w => bit (P w))

theorem Condition.indicator (h : Condition F P) : Signs F (fun w => bit (P w)) := h

theorem Condition.congr (h : Condition F P) (e : ∀ w, P w ↔ Q w) : Condition F Q :=
  (funext fun w => propext (e w) : P = Q) ▸ h

theorem Condition.not (h : Condition F P) : Condition F (fun w => ¬P w) := by
  apply ((Signs.one F).sub h.indicator).congr
  intro w;by_cases e : P w <;> simp [e,bit]

theorem Condition.and (h : Condition F P) (t : Condition F Q) : Condition F (fun w => P w ∧ Q w) := by
  apply (h.indicator.mul t.indicator).congr
  intro w;by_cases e : P w <;> simp [e,bit]

theorem Condition.or (h : Condition F P) (t : Condition F Q) : Condition F (fun w => P w ∨ Q w) :=
  (h.not.and t.not).not.congr fun _ => by tauto

theorem Form.nonzeroAt (h : Form F a) : Condition F (fun w => val a w ≠ 0) := by
  apply ((Signs.basic h).mul (Signs.basic h)).congr
  intro w;by_cases e : val a w = 0
  · simp [e,bit]
  simp [bit,e,sign_square e]

theorem Form.posAt (h : Form F a) : Condition F (fun w => 0 < val a w) := by
  apply (((Signs.basic h).add h.nonzeroAt.indicator).scale (Reg.two F).inv).congr
  intro w
  rcases lt_trichotomy (val a w) 0 with b|b|b
  · norm_num [bit,SignTable.neg b,b.ne,not_lt.mpr b.le]
  · norm_num [bit,b]
  · norm_num [bit,pos b,b,b.ne']

end SU8.SignTable
