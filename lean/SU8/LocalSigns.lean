import SU8.RealChoices
import Mathlib.Topology.LocallyConstant.Basic

/-! Real signs and the first nonzero Taylor coefficient at
a real argument. All multiplicities here are over the real field. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

def sgn (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0

theorem pos (h : 0 < x) : sgn x = 1 := if_pos h
theorem neg (h : x < 0) : sgn x = -1 := by simp [sgn,h,not_lt.mpr h.le]
@[simp] theorem zero : sgn 0 = 0 := by simp [sgn]
@[simp] theorem one : sgn 1 = 1 := pos one_pos

theorem times (x y : ℝ) : sgn (x*y) = sgn x * sgn y := by
  rcases lt_trichotomy x 0 with a|rfl|a <;>
    rcases lt_trichotomy y 0 with b|rfl|b <;> try simp only [zero_mul,mul_zero,zero]
  · rw [neg a,neg b,pos (mul_pos_of_neg_of_neg a b)];norm_num
  · rw [neg a,pos b,neg (mul_neg_of_neg_of_pos a b)];ring
  · rw [pos a,neg b,neg (mul_neg_of_pos_of_neg a b)];ring
  · rw [pos a,pos b,pos (mul_pos a b),one_mul]

theorem sign_pow (x : ℝ) (n : ℕ) : sgn (x^n) = sgn x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,times,ih,pow_succ]

theorem sign_square (h : x ≠ 0) : sgn x * sgn x = 1 := by
  rw [← times,pos (mul_self_pos.mpr h)]

theorem same_sign (h : x ≠ 0) : ∀ᶠ y in 𝓝 x, sgn y = sgn x ∧ y ≠ 0 := by
  rcases lt_or_gt_of_ne h with a|a
  · filter_upwards [eventually_lt_nhds a] with y b
    exact ⟨(neg b).trans (neg a).symm,b.ne⟩
  filter_upwards [eventually_gt_nhds a] with y b
  exact ⟨(pos b).trans (pos a).symm,b.ne'⟩

def core (p : ℝ[X]) (x : ℝ) := p /ₘ (X-C x)^rootMultiplicity x p
def atRight (p : ℝ[X]) (x : ℝ) := sgn ((core p x).eval x)
def atLeft (p : ℝ[X]) (x : ℝ) := (-1:ℝ)^rootMultiplicity x p * atRight p x
def rise (p : ℝ[X]) (x : ℝ) := atRight p x - atLeft p x

theorem factor (p : ℝ[X]) (x : ℝ) : (X-C x)^rootMultiplicity x p * core p x = p :=
  pow_mul_divByMonic_rootMultiplicity_eq _ _

theorem regular (hp : p ≠ 0) (x : ℝ) : (core p x).eval x ≠ 0 :=
  eval_divByMonic_pow_rootMultiplicity_ne_zero _ hp

theorem local_factor {m : ℕ} (h : p = (X-C x)^m * q) (e : q.eval x ≠ 0) :
    rootMultiplicity x p = m ∧ core p x = q := by
  have n : q ≠ 0 := by rintro rfl;exact e eval_zero
  have d : (X-C x)^m ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have a : rootMultiplicity x p = m := by
    rw [h,rootMultiplicity_mul (mul_ne_zero d n),rootMultiplicity_X_sub_C_pow,
      rootMultiplicity_eq_zero e,add_zero]
  have b := factor p x
  rw [a] at b
  exact ⟨a,mul_left_cancel₀ d (b.trans h)⟩

theorem outside (h : p.eval x ≠ 0) :
    atRight p x = sgn (p.eval x) ∧ atLeft p x = sgn (p.eval x) := by
  obtain ⟨a,b⟩ := local_factor (m:=0) (p:=p) (by simp) h
  simp [atLeft,atRight,a,b]

theorem nearby (hp : p ≠ 0) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, y ≠ x → p.eval y ≠ 0 ∧
      sgn (p.eval y) = if x < y then atRight p x else atLeft p x := by
  filter_upwards [(core p x).continuousAt.eventually (same_sign (regular hp x))] with y g
  intro h
  have d : p.eval y = (y-x)^rootMultiplicity x p * (core p x).eval y := by
    simpa only [eval_mul,eval_pow,eval_sub,eval_X,eval_C] using congrArg (eval y) (factor p x).symm
  rw [d,times,sign_pow,g.1]
  refine ⟨mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h)) g.2,?_⟩
  split
  next a => rw [pos (sub_pos.mpr a),one_pow,one_mul];rfl
  next a => rw [neg (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp a) h))];rfl

end SU8.SignTable
