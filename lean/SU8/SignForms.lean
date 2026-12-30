import SU8.SignConditions

/-! Polynomials of uniformly bounded degree. All coefficient
operations are independent of the specialization. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}

structure Form (F : Domain D) (a : D → ℝ[X]) : Prop where
  bound : ∃ n, ∀ d, (a d).natDegree ≤ n
  coeff : ∀ j, Reg F (fun d => (a d).coeff j)

theorem Form.congr (ha : Form F a) (b' : ∀ d, a d = b d) : Form F b := funext b' ▸ ha

theorem Form.const (h : Reg F f) : Form F (fun d => C (f d)) := by
  refine ⟨⟨0,fun d => by simp⟩,fun j => ?_⟩
  simp only [coeff_C]
  by_cases e : j = 0
  · simpa [e]
  simpa [e] using Reg.zero F

theorem Form.zero (F : Domain D) : Form F (fun _ => 0) := by
  simpa using Form.const (Reg.zero F)

theorem Form.one (F : Domain D) : Form F (fun _ => 1) := by
  simpa using Form.const (Reg.one F)

theorem Form.variable (F : Domain D) : Form F (fun _ => X) := by
  refine ⟨⟨1,fun _ => le_of_eq natDegree_X⟩,fun j => ?_⟩
  by_cases e : 1 = j
  · simpa [coeff_X,e] using Reg.one F
  simpa [coeff_X,e] using Reg.zero F

theorem Form.add (ha : Form F a) (hb : Form F b) : Form F (fun d => a d+b d) := by
  obtain ⟨r,hr⟩ := ha.bound
  obtain ⟨s,hs⟩ := hb.bound
  refine ⟨⟨max r s,fun d => (natDegree_add_le _ _).trans (max_le_max (hr d) (hs d))⟩,fun j => ?_⟩
  simpa only [coeff_add] using (ha.coeff j).add (hb.coeff j)

theorem Form.neg (ha : Form F a) : Form F (fun d => -a d) :=
  ⟨by simpa using ha.bound,fun j => by simpa using (ha.coeff j).neg⟩

theorem Form.sub (ha : Form F a) (hb : Form F b) : Form F (fun d => a d-b d) :=
  (ha.add hb.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem Form.mul (ha : Form F a) (hb : Form F b) : Form F (fun d => a d*b d) := by
  obtain ⟨r,hr⟩ := ha.bound
  obtain ⟨s,hs⟩ := hb.bound
  refine ⟨⟨r+s,fun d => natDegree_mul_le.trans (Nat.add_le_add (hr d) (hs d))⟩,fun j => ?_⟩
  simp only [coeff_mul]
  exact Reg.sum (Finset.antidiagonal j) (w:=fun (k : ℕ × ℕ) d => (a d).coeff k.1*(b d).coeff k.2)
    (fun k _ => (ha.coeff _).mul (hb.coeff _))

theorem Form.pow (ha : Form F a) (k : ℕ) : Form F (fun d => (a d)^k) := by
  induction k with
  | zero => simpa using Form.one F
  | succ k ih => simpa only [pow_succ] using ih.mul ha

theorem Form.deriv (ha : Form F a) : Form F (fun d => derivative (a d)) := by
  obtain ⟨r,hr⟩ := ha.bound
  refine ⟨⟨r,fun d => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hr d))⟩,fun j => ?_⟩
  simp only [coeff_derivative]
  exact (ha.coeff _).mul ((Reg.nat F _).add (Reg.one F))

theorem Form.branch [∀ d, Decidable (u d)] (e : Test F u) (ha : Form F a) (hb : Form F b) :
    Form F (fun d => if u d then a d else b d) := by
  obtain ⟨r,hr⟩ := ha.bound
  obtain ⟨s,hs⟩ := hb.bound
  refine ⟨⟨max r s,fun d => ?_⟩,fun j => ?_⟩
  · split
    · exact le_max_of_le_left (hr d)
    · exact le_max_of_le_right (hs d)
  exact (Reg.branch e (ha.coeff j) (hb.coeff j)).congr fun d => by split <;> rfl

end SU8.SignTable
