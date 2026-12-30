import SU8.CubicParity
import SU8.CubicRing

/-! Compute a resultant as a three-column determinant in any
commutative ring in which the leading coefficient is a unit. -/
open Matrix Finset Polynomial SU8.CubicColumns SU8.Elimination
noncomputable section
namespace SU8.CubicRing
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000

variable {R : Type} [CommRing R] {p : V R} {b : ℕ → R} {m : ℕ}

structure Law (b : ℕ → R) (p : V R) : Prop where
  unit : IsUnit (b 3)
  rel : ∀ i : Fin 3, b 3 * p i = -b i.val

theorem step_eq (h : Law b p) (a : R) (v : Elem p) (i : Fin 3) :
    step b (fun j => a * vec v j) i = a*b 3 * vec (v*gen p) i := by
  rw [shift]
  fin_cases i <;> simp [step,vec]
  · have ht : b 3 * p 0 = -b 0 := h.rel 0
    linear_combination -a*v.c * ht
  · have ht : b 3 * p 1 = -b 1 := h.rel 1
    linear_combination -a*v.c * ht
  · have ht : b 3 * p 2 = -b 2 := h.rel 2
    linear_combination -a*v.c * ht

theorem power_eq (h : Law b p) (i : ℕ) (j : Fin 3) :
    powers b i j = b 3^i * vec (gen p ^ i) j := by
  induction i generalizing j with
  | zero => fin_cases j <;> simp [powers,vec]
  | succ i ih =>
    rw [powers,funext ih,step_eq h,pow_succ,pow_succ]

theorem col_eq (h : Law b p) {i : ℕ} (hi : i ≤ m+2) (j : Fin 3) :
    col m b i j = b 3^(m+2)*vec (gen p ^ i) j := by
  rw [CubicColumns.col,power_eq h,← mul_assoc,← pow_add,Nat.sub_add_cancel hi]

def substitute (p : V R) (m : ℕ) (g : ℕ → R) :=
  ∑ k ∈ range (m+1), emb p (g k) * gen p ^ k

theorem column_eq (h : Law b p) (m : ℕ) (g : ℕ → R) :
    tailBlock m b g = b 3^(m+2) • table (substitute p m g) := by
  ext i j
  rw [table,smul_apply,of_apply,smul_eq_mul]
  change tailBlock m b g i j = _ * coord p i (substitute p m g * gen p ^ j.val)
  rw [substitute,Finset.sum_mul,map_sum,Finset.mul_sum,tailBlock,of_apply]
  apply sum_congr rfl
  intro k hk
  have hh := mem_range.mp hk
  rw [mul_assoc,← pow_add,coord_emb,col_eq h (by omega)]
  ring

theorem norm_eq (h : Law b p) (even : Even m) (g : ℕ → R) :
    (syl 3 m b g).det = b 3^m * norm (substitute p m g) := by
  apply (IsUnit.pow 3 (IsUnit.pow (m+2) h.unit)).mul_right_cancel
  rw [← transform_det b even,identity,column_eq h,det_smul,Fintype.card_fin,
    transform_det b even,norm]
  ring

theorem evaluate (p : V R) {g : R[X]} (h : g.natDegree ≤ m) :
    substitute p m g.coeff = eval₂RingHom (emb p) (gen p) g := by
  change _ = eval₂ _ _ _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h)]
  rfl

theorem polynomial_norm (h : Law b p) (even : Even m) {g : R[X]} (hg : g.natDegree ≤ m) :
    (syl 3 m b g.coeff).det =
      b 3^m * norm (eval₂RingHom (emb p) (gen p) g) := by
  rw [norm_eq h even,evaluate _ hg]

def inverseVector (b : ℕ → R) (r : R) : V R := fun i => -r*b i.val

theorem normalized (b : ℕ → R) (r : R) (h : b 3 * r = 1) :
    Law b (inverseVector b r) := by
  refine ⟨isUnit_of_mul_eq_one _ _ h,fun i => ?_⟩
  rw [inverseVector,← mul_assoc,mul_neg,h,neg_mul,one_mul]

end SU8.CubicRing
