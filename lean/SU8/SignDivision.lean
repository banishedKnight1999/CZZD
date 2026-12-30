import SU8.SignDegree

/-! Cancel one term or lower the degree of the divisor.
The masks keep both alternatives defined on the whole domain. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}

theorem lower_degree (h : p.natDegree ≤ m) (e : p.coeff m = 0) : p.natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases a : j = m
  · exact a ▸ e
  exact coeff_eq_zero_of_natDegree_lt (by omega)

def cancel (p q : ℝ[X]) (m n : ℕ) := C (q.coeff n / p.coeff m) * X^(n-m)

theorem cancel_degree (ha : p.natDegree ≤ m) (hb : q.natDegree ≤ n)
    (h : m ≤ n) (e : p.coeff m ≠ 0) : (q-p*cancel p q m n).natDegree ≤ n-1 := by
  unfold cancel
  rw [← mul_assoc]
  apply lower_degree
  · apply (natDegree_sub_le _ _).trans (max_le hb _)
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    have t := (natDegree_mul_C_le p (q.coeff n / p.coeff m)).trans ha
    omega
  rw [coeff_sub,coeff_mul_X_pow',if_pos (Nat.sub_le n m),show n-(n-m)=m by omega,
    coeff_mul_C,mul_div_cancel₀ _ e,sub_self]

def Budget (F : Domain D) (k : ℕ) := ∀ (m n : ℕ), m+n < k →
  ∀ (a b : D → ℝ[X]), Form F a → Form F b →
    (∀ d, (a d).natDegree ≤ m) → (∀ d, (b d).natDegree ≤ n) →
      Reg F (fun d => cIndex (a d) (b d))

theorem division (ha : Form F a) (hb : Form F b)
    (pa : ∀ d, (a d).natDegree ≤ m) (pb : ∀ d, (b d).natDegree ≤ n)
    (h : m ≤ n) (ih : Budget F (m+n)) : Reg F (fun d => cIndex (a d) (b d)) := by
  by_cases e : m = 0
  · apply (Reg.zero F).congr
    intro d
    have g := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (e ▸ pa d))
    rw [g];simp [cIndex]
  have u := (ha.coeff m).nonzero
  have t := Form.branch u (Form.zero F) ha
  have g : Form F (fun d => cancel (a d) (b d) m n) :=
    (Form.const ((hb.coeff n).div (ha.coeff m))).mul ((Form.variable F).pow (n-m))
  have w := Form.branch u (hb.sub (ha.mul g)) (Form.zero F)
  have s := ih (m-1) n (by omega) _ _ t hb (by
    intro d;split
    · simp
    next v => exact lower_degree (pa d) (not_ne_iff.mp v)) pb
  have r := ih m (n-1) (by omega) _ _ ha w pa (by
    intro d;split
    next v => exact cancel_degree (pa d) (pb d) h v
    · simp)
  apply (Reg.branch u r s).congr
  intro d;split
  · exact subtract _ _ _
  · rfl

theorem unlimited (F : Domain D) (k : ℕ) : Budget F k := by
  induction k with
  | zero => intro _ _ h;omega
  | succ k ih =>
    intro m n h a b ha hb pa pb
    have t : Budget F (m+n) := by
      intro u v w;exact ih u v (by omega)
    rcases le_total m n with g|g
    · exact division ha hb pa pb g t
    have r := division hb ha pb pa g (by rw [add_comm];exact t)
    apply ((ha.mul hb).ends.sub r).congr
    intro d
    rw [← reciprocity,add_sub_cancel_right]

theorem Form.index (ha : Form F a) (hb : Form F b) :
    Reg F (fun d => cIndex (a d) (b d)) := by
  obtain ⟨s,t⟩ := ha.bound
  obtain ⟨r,g⟩ := hb.bound
  exact unlimited F (s+r+1) s r (by omega) a b ha hb t g

theorem Form.query (ha : Form F a) (hb : Form F b) :
    Reg F (fun d => SignTable.query (a d) (b d)) :=
  ((ha.index (ha.deriv.mul hb)).div (Reg.two F)).congr fun _ => (sturm _ _).symm

end SU8.SignTable
