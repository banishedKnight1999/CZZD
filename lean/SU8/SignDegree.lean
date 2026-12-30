import SU8.SignForms
import SU8.SignQuery

/-! Tests on the specialized degree, including the zero
polynomial. The same finite coefficient bound works at every input. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}

theorem Form.evaluate (ha : Form F a) (hf : Reg F f) :
    Reg F (fun d => (a d).eval (f d)) := by
  obtain ⟨k,hk⟩ := ha.bound
  apply (Reg.sum (Finset.range (k+1)) (w:=fun j d => (a d).coeff j*f d^j)
    (fun j _ => (ha.coeff j).mul (hf.pow j))).congr
  intro d
  exact (eval_eq_sum_range' (Nat.lt_succ_of_le (hk d)) _).symm

theorem Form.isZero (ha : Form F a) : Test F (fun d => a d = 0) := by
  obtain ⟨k,hk⟩ := ha.bound
  apply (Test.all (Finset.range (k+1)) (w:=fun j d => (a d).coeff j = 0)
    (fun j _ => (ha.coeff j).eq (Reg.zero F))).congr
  intro d
  constructor
  · intro h;ext j
    rw [coeff_zero]
    by_cases b : j < k+1
    · exact h j (Finset.mem_range.mpr b)
    exact coeff_eq_zero_of_natDegree_lt ((hk d).trans_lt (by omega))
  · intro h; simp [h]

theorem Form.degreeLE (ha : Form F a) (k : ℕ) : Test F (fun d => (a d).natDegree ≤ k) := by
  obtain ⟨n,hn⟩ := ha.bound
  apply (Test.all ((Finset.range (n+1)).filter (k < ·)) (w:=fun j d => (a d).coeff j = 0)
    (fun j _ => (ha.coeff j).eq (Reg.zero F))).congr
  intro d
  rw [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j hj
    by_cases b : j < n+1
    · exact h j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b,hj⟩)
    exact coeff_eq_zero_of_natDegree_lt ((hn d).trans_lt (by omega))
  exact fun h j hj => h j (Finset.mem_filter.mp hj).2

theorem Form.degreeEq (ha : Form F a) (k : ℕ) : Test F (fun d => (a d).natDegree = k) := by
  cases k with
  | zero => exact (ha.degreeLE 0).congr fun _ => by omega
  | succ k => exact ((ha.degreeLE (k+1)).and (ha.degreeLE k).not).congr fun _ => by omega

theorem Form.lookup (ha : Form F a) {w : ℕ → D → ℝ} (g : ∀ k, Reg F (w k)) :
    Reg F (fun d => w (a d).natDegree d) := by
  obtain ⟨n,hn⟩ := ha.bound
  apply (Reg.sum (Finset.range (n+1)) (w:=fun j d => bit ((a d).natDegree = j) * w j d)
    (fun j _ => (ha.degreeEq j).asReal.mul (g j))).congr
  intro d
  simp [bit,Finset.sum_ite_eq,Nat.lt_succ_of_le (hn d)]

theorem Form.leading (ha : Form F a) : Reg F (fun d => (a d).leadingCoeff) :=
  ha.lookup (w:=fun j d => (a d).coeff j) ha.coeff

theorem Form.ends (ha : Form F a) : Reg F (fun d => descent (a d)) :=
  ha.leading.sign.sub ((ha.lookup (w:=fun j _ => (-1)^j)
    (fun j => (Reg.one F).neg.pow j)).mul ha.leading.sign)

end SU8.SignTable
