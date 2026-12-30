import SU8.QuadraticFour
import Mathlib.LinearAlgebra.Determinant

/-! Pfaffian covariance for alternating four by four matrices.
The normalization is twice the polarization in Appendix C.2. -/
open Matrix SU8.PolarPolynomial
noncomputable section
namespace SU8.PfaffianFour
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

variable {R : Type} [CommRing R]

abbrev Vec (R : Type) := Fin 4 → R

def pf (A : M 4 R) :=
  A 0 1*A 2 3 - A 0 2*A 1 3 + A 0 3*A 1 2

def beta (A B : M 4 R) := pf (A+B) - pf A - pf B

def cross (A : M 4 R) (v : Fin 4 → Vec R) :=
  ((v 0) ⬝ᵥ A *ᵥ (v 1)) * ((v 2) ⬝ᵥ A *ᵥ (v 3)) -
  ((v 0) ⬝ᵥ A *ᵥ (v 2)) * ((v 1) ⬝ᵥ A *ᵥ (v 3)) +
  ((v 0) ⬝ᵥ A *ᵥ (v 3)) * ((v 1) ⬝ᵥ A *ᵥ (v 2))

theorem cross_pf (A X : M 4 R) : cross A Xᵀ = pf (Xᵀ*A*X) := by
  rw [Matrix.mul_assoc]
  rfl

private abbrev idx : DecidableEq (Fin 4) := inferInstance

def volume (A : M 4 R) : MultilinearMap R (fun _ : Fin 4 => Vec R) R where
  toFun := cross A
  map_update_add' := by
    intro d m i x y
    have e : d = idx := Subsingleton.elim _ _
    subst d
    fin_cases i <;>
      simp (config := { decide := true }) only [cross,Function.update,
        dif_pos,dif_neg,add_dotProduct,mulVec_add,dotProduct_add] <;> ring
  map_update_smul' := by
    intro d m i r x
    have e : d = idx := Subsingleton.elim _ _
    subst d
    fin_cases i <;>
      simp (config := { decide := true }) only [cross,Function.update,
        dif_pos,dif_neg,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul] <;> ring

variable [IsDomain R] [CharZero R] {A B : M 4 R}

omit [IsDomain R] [CharZero R] in
theorem skew_pair (h : Aᵀ = -A) (v w : Vec R) :
    v ⬝ᵥ A *ᵥ w = -(w ⬝ᵥ A *ᵥ v) := by
  rw [dotProduct_mulVec,← mulVec_transpose,h,neg_mulVec,neg_dotProduct,dotProduct_comm]

theorem diagonal_zero (h : Aᵀ = -A) (v : Vec R) : v ⬝ᵥ A *ᵥ v = 0 := by
  apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
  rw [two_mul,mul_zero]
  exact add_eq_zero_iff_eq_neg.mpr (skew_pair h _ _)

theorem repeated (h : Aᵀ = -A) (v : Fin 4 → Vec R)
    (i j : Fin 4) (e : v i = v j) (ne : i ≠ j) : cross A v = 0 := by
  have s (i j : Fin 4) (_hi : j < i) : v i ⬝ᵥ A *ᵥ v j = -(v j ⬝ᵥ A *ᵥ v i) :=
    skew_pair h _ _
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · change v 0 = v 1 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 0 = v 2 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 0 = v 3 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 1 = v 0 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · exact (ne rfl).elim
  · change v 1 = v 2 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 1 = v 3 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 2 = v 0 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 2 = v 1 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · exact (ne rfl).elim
  · change v 2 = v 3 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 3 = v 0 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 3 = v 1 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · change v 3 = v 2 at e
    rw [cross,e]
    simp (disch := decide) only [diagonal_zero h,s]
    ring
  · exact (ne rfl).elim

def form (h : Aᵀ = -A) : AlternatingMap R (Vec R) R (Fin 4) where
  toMultilinearMap := volume A
  map_eq_zero_of_eq' := repeated h

theorem pf_map (h : Aᵀ = -A) (X : M 4 R) : pf (Xᵀ*A*X) = X.det * pf A := by
  have e := AlternatingMap.eq_smul_basis_det (Pi.basisFun R (Fin 4)) (form h)
  have b : (Pi.basisFun R (Fin 4) : Fin 4 → Vec R) = (1 : M 4 R)ᵀ := by
    funext i j
    simp [Pi.basisFun_apply,Pi.single_apply,one_apply]
  rw [Pi.basisFun_det,b] at e
  have f := congrArg (fun m : AlternatingMap R (Vec R) R (Fin 4) => m Xᵀ) e
  change cross A Xᵀ = cross A (1:M 4 R)ᵀ * Xᵀ.det at f
  rw [cross_pf,cross_pf,transpose_one,one_mul,mul_one,det_transpose,mul_comm (pf A)] at f
  exact f

theorem beta_map (ha : Aᵀ = -A) (hb : Bᵀ = -B) (X : M 4 R) :
    beta (Xᵀ*A*X) (Xᵀ*B*X) = X.det * beta A B := by
  have h : (A+B)ᵀ = -(A+B) := by rw [transpose_add,ha,hb,neg_add]
  rw [beta,← Matrix.add_mul,← Matrix.mul_add,pf_map h,pf_map ha,pf_map hb,beta]
  ring

end SU8.PfaffianFour
