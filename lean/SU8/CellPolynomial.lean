import SU8.SignSupport

/-! One nonzero polynomial supplies sample points for
all bounded and unbounded sign intervals, including isolated zeros. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}

theorem Form.sum (s : Finset H) {w : H → D → ℝ[X]} (a : ∀ j ∈ s, Form F (w j)) :
    Form F (fun d => ∑ j ∈ s, w j d) := by
  induction s using Finset.induction_on with
  | empty => simpa using Form.zero F
  | @insert j s e ih =>
    simp only [Finset.sum_insert e]
    exact (a j (by simp)).add (ih fun k hk => a k (Finset.mem_insert_of_mem hk))

theorem Form.comp (ha : Form F a) (hb : Form F b) : Form F (fun d => (a d).comp (b d)) := by
  obtain ⟨n,h⟩ := ha.bound
  apply (Form.sum (Finset.range (n+1)) (w:=fun j d => C ((a d).coeff j)*(b d)^j)
    (fun j _ => (Form.const (ha.coeff j)).mul (hb.pow j))).congr
  intro d
  exact (eval₂_eq_sum_range' C (Nat.lt_succ_of_le (h d)) (b d)).symm

def cells (p : ℝ[X]) :=
  p * avoidZero (derivative p) * p.comp (X+1) * p.comp (X-1) * X

theorem Form.cells (ha : Form F a) : Form F (fun d => SignTable.cells (a d)) :=
  (((ha.mul ha.deriv.safe).mul (ha.comp ((Form.variable F).add (Form.one F)))).mul
    (ha.comp ((Form.variable F).sub (Form.one F)))).mul (Form.variable F)

theorem cells_ne (hp : p ≠ 0) : cells p ≠ 0 := by
  have u : p.comp (X+1) ≠ 0 := by
    intro h
    have e := congrArg (fun q : ℝ[X] => q.comp (X-1)) h
    simp [comp_assoc] at e
    exact hp e
  have v : p.comp (X-1) ≠ 0 := by
    intro h
    have e := congrArg (fun q : ℝ[X] => q.comp (X+1)) h
    simp [comp_assoc] at e
    exact hp e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp (avoid _)) u) v) X_ne_zero

theorem at_zero (p : ℝ[X]) : (cells p).eval 0 = 0 := by simp [cells]
theorem at_root (h : p.eval x = 0) : (cells p).eval x = 0 := by simp [cells,h]
theorem after_root (h : p.eval x = 0) : (cells p).eval (x+1) = 0 := by
  simp [cells,eval_comp,h]
theorem before_root (h : p.eval x = 0) : (cells p).eval (x-1) = 0 := by
  simp [cells,eval_comp,h]

theorem between (hp : p ≠ 0) (a : p.eval x = 0) (b : p.eval y = 0) (h : x < y) :
    ∃ z ∈ Ioo x y, (cells p).eval z = 0 := by
  obtain ⟨z,v,w⟩ := exists_deriv_eq_zero h p.continuous.continuousOn (a.trans b.symm)
  rw [p.deriv] at w
  exact ⟨z,v,by simp [cells,avoidZero,(derivative_order hp a).1,w]⟩

end SU8.SignTable
