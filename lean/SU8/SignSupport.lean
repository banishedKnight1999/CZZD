import SU8.SignSpan

/-! A finite list of sign tests is constant between the
roots of a single nonzero polynomial. Identically zero factors
are replaced by one before multiplication. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}

def Stable (a : D → ℝ[X]) (l : D × ℝ → ℝ) :=
  ∀ d x y, (∀ z ∈ uIcc x y, (a d).eval z ≠ 0) → l (d,x) = l (d,y)

def avoidZero (p : ℝ[X]) := if p = 0 then 1 else p

theorem avoid (p : ℝ[X]) : avoidZero p ≠ 0 := by
  unfold avoidZero;split <;> simp_all

theorem Form.safe (ha : Form F a) : Form F (fun d => avoidZero (a d)) :=
  Form.branch ha.isZero (Form.one F) ha

theorem interval_sign (p : ℝ[X]) (h : ∀ z ∈ uIcc x y, p.eval z ≠ 0) :
    sgn (p.eval x) = sgn (p.eval y) := by
  have t : (0:ℝ) ∉ uIcc (p.eval x) (p.eval y) := by
    intro e
    obtain ⟨z,hz,v⟩ := intermediate_value_uIcc (a:=x) (b:=y) p.continuous.continuousOn e
    exact h z hz v
  rw [mem_uIcc] at t
  rcases lt_or_gt_of_ne (h x left_mem_uIcc) with a|a <;>
    rcases lt_or_gt_of_ne (h y right_mem_uIcc) with b|b
  · rw [neg a,neg b]
  · exact False.elim (t (Or.inl ⟨a.le,b.le⟩))
  · exact False.elim (t (Or.inr ⟨b.le,a.le⟩))
  · rw [pos a,pos b]

theorem Signs.support (h : Signs F l) :
    ∃ a, Form F a ∧ (∀ d, a d ≠ 0) ∧ Stable a l := by
  induction h with
  | @basic a h =>
    refine ⟨_,h.safe,fun _ => avoid _,?_⟩
    intro d x y e
    by_cases g : a d = 0
    · simp [val,g]
    exact interval_sign _ (by simpa only [avoidZero,if_neg g] using e)
  | scale _ _ ih =>
    obtain ⟨a,g,e,u⟩ := ih
    exact ⟨a,g,e,fun d x y v => congrArg (_ * ·) (u d x y v)⟩
  | add _ _ i j =>
    obtain ⟨a,g,e,u⟩ := i
    obtain ⟨b,h,t,w⟩ := j
    refine ⟨_,g.mul h,fun d => mul_ne_zero (e d) (t d),fun d x y v => ?_⟩
    simp only [eval_mul,mul_ne_zero_iff] at v
    exact congrArg₂ (· + ·) (u d x y fun z hz => (v z hz).1) (w d x y fun z hz => (v z hz).2)

end SU8.SignTable
