import SU8.ProxySymbols

/-! The two homogeneous quartics are complex. The product of their
resultant with its coefficientwise conjugate has integral coefficients.
All substitutions commute with the original determinant formula. -/
open Polynomial Finset SU8.PolarPolynomial SU8.TransferK SU8.GaussianPoly
open SU8.Elimination SU8.ResultantDegree
noncomputable section
namespace SU8.FourthForm
set_option maxRecDepth 7500
set_option maxHeartbeats 1200000

variable {R S : Type} [CommRing R] [CommRing S]

def sumForm (f : ℕ → ℕ → R) (j : ℕ) : R[X] :=
  C (2*(f 0 j+f 4 j)+2*f 2 j) + C (f 3 j-f 1 j)*X^1 + C (f 0 j+f 4 j)*X^2

def diffForm (f : ℕ → ℕ → R) (j : ℕ) : R[X] :=
  C (f 1 j+f 3 j) + C (f 4 j-f 0 j)*X^1

def resultant (V : M 8 R) :=
  C (half R ^ 4) * SourceForms.det 4 4 (sumForm (raw V)) (diffForm (raw V))

theorem sum_degree (f : ℕ → ℕ → R) : ResultantDegree.weighted 4 2 0 (sumForm f) := by
  intro i _
  simp only [zero_mul,add_zero,sumForm]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]; decide
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by decide))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

theorem diff_degree (f : ℕ → ℕ → R) : ResultantDegree.weighted 4 1 0 (diffForm f) := by
  intro i _
  simp only [zero_mul,add_zero,diffForm]
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)

theorem degree (V : M 8 R) : (resultant V).natDegree ≤ 12 :=
  (natDegree_C_mul_le _ _).trans (ResultantDegree.quartic (sum_degree _) (diff_degree _))

theorem sum_map (φ : R →+* S) (V : M 8 R) :
    Polynomial.map φ ∘ sumForm (raw V) = sumForm (raw (φ.mapMatrix V)) := by
  funext j
  simp only [Function.comp_apply,sumForm,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    map_add φ,map_mul φ,map_ofNat φ,map_sub φ,raw_map φ]

theorem diff_map (φ : R →+* S) (V : M 8 R) :
    Polynomial.map φ ∘ diffForm (raw V) = diffForm (raw (φ.mapMatrix V)) := by
  funext j
  simp only [Function.comp_apply,diffForm,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    map_add φ,map_sub φ,raw_map φ]

theorem resultant_map (φ : R →+* S) (V : M 8 R) :
    (resultant V).map φ = resultant (φ.mapMatrix V) := by
  have t := SourceForms.det_map φ 4 4 (sumForm (raw V)) (diffForm (raw V))
  rw [sum_map,diff_map] at t
  unfold resultant
  rw [Polynomial.map_mul,Polynomial.map_C,map_pow,half,map_ofNat,t];rfl

def part (x : G R → R) (p : (G R)[X]) : R[X] :=
  ∑ j ∈ range 13, C (x (p.coeff j))*X^j

def norm (p : (G R)[X]) : R[X] := part Radical.Pair.a p ^ 2 + part Radical.Pair.b p ^ 2

theorem part_degree (x : G R → R) (p : (G R)[X]) : (part x p).natDegree ≤ 12 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have := mem_range.mp hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))

theorem norm_degree (p : (G R)[X]) : (norm p).natDegree ≤ 24 := by
  apply natDegree_add_le_of_degree_le
  all_goals exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (part_degree _ p))

theorem part_coeff (x : G R → R) (p : (G R)[X]) (j : ℕ) :
    (part x p).coeff j = if j < 13 then x (p.coeff j) else 0 := by
  simp only [part,finset_sum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range]

theorem components (φ : R →+* S) (i : S) (hi : i^2 = -1) {p : (G R)[X]}
    (hp : p.natDegree ≤ 12) :
    p.map (character φ i hi) =
      (part Radical.Pair.a p).map φ + C i * (part Radical.Pair.b p).map φ := by
  ext j
  rw [coeff_map,coeff_add,coeff_C_mul,coeff_map,coeff_map,part_coeff,part_coeff,char_val]
  split
  next => rfl
  next h => rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)];simp

theorem norm_map (φ : R →+* S) (i : S) (hi : i^2 = -1) {p : (G R)[X]}
    (hp : p.natDegree ≤ 12) :
    (norm p).map φ = p.map (character φ i hi) *
      p.map (character φ (-i) (by rw [neg_sq,hi])) := by
  rw [norm,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_pow,
    components _ _ _ hp,components _ _ _ hp,map_neg]
  have hh : C i ^ 2 = (-1:S[X]) := by rw [← map_pow,hi,map_neg,map_one]
  linear_combination ((part Radical.Pair.b p).map φ)^2 * hh

end SU8.FourthForm
