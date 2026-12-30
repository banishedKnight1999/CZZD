import SU8.PfaffianFour
import SU8.ExteriorGenerators

/-! Moving a congruence from one factor of the Pfaffian pairing
to the other. No matrix inverse is taken at a singular fiber. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart SU8.PfaffianFour
noncomputable section
namespace SU8.ExteriorPair
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500

variable {R : Type} [CommRing R] {A B X Y : M 4 R} {i : R}

theorem symm (A B : M 4 R) : beta A B = beta B A := by
  rw [beta,beta,add_comm A B]
  ring

theorem scale_right (A B : M 4 R) (a : R) : beta A (a • B) = a * beta A B := by
  simp only [beta,pf,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pairing (h : Aᵀ = -A) (i : R) (j : Fin 3) :
    ((familyAt (-i) j)ᵀ * A).trace = -2 * beta (familyAt i j) A := by
  have e (u v : Fin 4) (_hv : v < u) : A u v = -A v u :=
    congrArg (fun X : M 4 R => X v u) h
  fin_cases j <;>
    simp [familyAt,beta,pf,trace,Fin.sum_univ_four,mul_apply] <;>
    simp (disch := decide) only [e] <;> ring

theorem alter (X : M 4 R) (ha : Aᵀ = -A) : (Xᵀ*A*X)ᵀ = -(Xᵀ*A*X) := by
  rw [transpose_mul,transpose_mul,ha,transpose_transpose,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc]

def N (i : R) (X : M 4 R) := wedge (generators i) (generators (-i)) X X

theorem read (hi : i^2 = -1) (X : M 4 R) (j k : Fin 3) :
    N i X j k = half R^2 * (-2*beta (generators i k) (Xᵀ*generators i j*X)) := by
  have h := pairing (alter X (skew i hi j)) i k
  rw [← entries i hi,← entries (-i) (by rw [neg_sq,hi])] at h
  rw [N,wedge,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,h]

variable [IsDomain R] [CharZero R]

theorem move (ha : Aᵀ = -A) (hb : Bᵀ = -B) {a : R} (h : Y*X = a • (1:M 4 R)) :
    X.det * beta A (Yᵀ*B*Y) = a^2 * beta B (Xᵀ*A*X) := by
  have v : Xᵀ*(Yᵀ*B*Y)*X = (a^2) • B := by
    calc
      _ = (Y*X)ᵀ*B*(Y*X) := by simp only [transpose_mul,mul_assoc]
      _ = _ := by
        rw [h,transpose_smul,transpose_one,Matrix.smul_mul,one_mul,Matrix.mul_smul,
          mul_one,smul_smul,sq]
  rw [← beta_map ha (alter Y hb),v,scale_right,symm]

theorem reverse (hi : i^2 = -1) {a : R} (h : Y*X = a • (1:M 4 R)) :
    X.det • N i Y = (a^2) • (N i X)ᵀ := by
  ext j k
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,transpose_apply,read hi,read hi]
  linear_combination half R^2*(-2)*move (skew i hi k) (skew i hi j) h

end SU8.ExteriorPair
