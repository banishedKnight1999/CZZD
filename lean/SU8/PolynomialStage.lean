import SU8.SignedChoice
import SU8.SignedQuotient
import SU8.WidthStage
import SU8.GridPolynomial

/-! Polynomial evaluation with a fixed degree bound. The degree
can fall on exceptional inputs. Coefficients above the actual
degree are zero, and all computations use the same bound. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

structure Poly (S : Stage) (p : Val S ℤ[X]) : Prop where
  degree : ∃ n, ∀ i x, (p i x).natDegree ≤ n
  coeff : ∀ j, Z S (fun i x => (p i x).coeff j)

theorem Poly.lift (h : Poly S p) (k : S.Shape → ℕ) (r : State S) :
    Poly (loop S k r) (fun j => p j.1) := by
  obtain ⟨d,w⟩ := h.degree
  exact ⟨⟨d,fun j => w j.1⟩,fun l => (h.coeff l).lift k r⟩

theorem Z.sum {α : Type} (s : Finset α) (f : α → Val S ℤ)
    (h : ∀ j ∈ s, Z S (f j)) : Z S (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Z.const S 0
  | @insert a s e ih =>
    simp only [Finset.sum_insert e]
    exact (h a (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem Z.prod {α : Type} (s : Finset α) (f : α → Val S ℤ)
    (h : ∀ j ∈ s, Z S (f j)) : Z S (fun i x => ∏ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Z.const S 1
  | @insert a s e ih =>
    simp only [Finset.prod_insert e]
    exact (h a (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem Poly.eval (h : Poly S p) (g : Z S z) :
    Z S (fun i x => Polynomial.eval (z i x) (p i x)) := by
  obtain ⟨d,w⟩ := h.degree
  exact (Z.sum (Finset.range (d+1)) (fun j i x => (p i x).coeff j*z i x^j)
    (fun j _ => (h.coeff j).mul (g.pow j))).congr fun i x =>
    (eval_eq_sum_range' (Nat.lt_succ_of_le (w i x)) _).symm

theorem Poly.deriv (h : Poly S p) : Poly S (fun i x => derivative (p i x)) := by
  obtain ⟨d,w⟩ := h.degree
  refine ⟨⟨d,fun i x => (natDegree_derivative_le _).trans
    ((Nat.sub_le _ 1).trans (w i x))⟩,fun j => ?_⟩
  apply ((h.coeff (j+1)).mul (Z.const S (j+1))).congr
  intro i x
  simp [coeff_derivative,mul_comm]

theorem Poly.neg (h : Poly S p) : Poly S (fun i x => -p i x) := by
  obtain ⟨d,w⟩ := h.degree
  exact ⟨⟨d,fun i x => by simpa using w i x⟩,
    fun j => (h.coeff j).neg.congr fun _ _ => (coeff_neg _ _).symm⟩

theorem coeff_neg_X (p : ℤ[X]) (j : ℕ) :
    (p.comp (-X)).coeff j = p.coeff j * (-1)^j := by
  rw [comp,eval₂_eq_sum_range' C (Nat.lt_succ_self p.natDegree)]
  simp only [finset_sum_coeff]
  have term (a : ℤ) (l : ℕ) : C a * (-X)^l = C (a*(-1)^l)*X^l := by
    rw [map_mul,map_pow,map_neg,map_one,mul_assoc,← mul_pow,neg_one_mul]
  simp only [term,coeff_C_mul_X_pow]
  by_cases e : j < p.natDegree+1
  · simp [e]
  · simp [e,coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega)]

theorem Poly.flip (h : Poly S p) : Poly S (fun i x => Newton.flip (p i x)) := by
  obtain ⟨d,w⟩ := h.degree
  refine ⟨⟨d,fun i x => by rw [Newton.flip_degree];exact w i x⟩,fun j => ?_⟩
  apply ((h.coeff j).mul (Z.const S ((-1)^j))).neg.congr
  intro i x;rw [Newton.flip,coeff_neg,coeff_neg_X]

end SU8.Circuit
