import SU8.NewtonFour
import SU8.PolarChange

/-! Even characteristic polynomial from the two odd traces.
A formal square root is sufficient for the determinant of H². -/
open Polynomial Matrix SU8.PolarPolynomial SU8.Radical
noncomputable section
namespace SU8.NewtonFour
set_option maxRecDepth 9500
set_option maxHeartbeats 1300000

variable {R T : Type} [CommRing R] [CommRing T] {A : M 4 R} {k : R}

structure Traces (A : M 4 R) (k : R) : Prop where
  first : A.trace = 0
  third : (A*(A*A)).trace = 0
  twice : (A*A).trace = 2*k

theorem Traces.map (h : Traces A k) (φ : R →+* T) :
    Traces (φ.mapMatrix A) (φ k) := by
  constructor
  · rw [← trace_map,h.first,map_zero]
  · rw [← map_mul,← map_mul,← trace_map,h.third,map_zero]
  · rw [← map_mul,← trace_map,h.twice,map_mul,map_ofNat]

theorem Traces.six (h : Traces A k) (z : R) :
    6*(z • (1 : M 4 R)-A).det = 6*(z^4-k*z^2+A.det) := by
  rw [newton,h.first,h.third,h.twice]
  ring

variable [IsDomain R] [CharZero R]

theorem Traces.det (h : Traces A k) (z : R) :
    (z • (1 : M 4 R)-A).det = z^4-k*z^2+A.det :=
  mul_left_cancel₀ (by norm_num : (6:R) ≠ 0) (h.six z)

theorem Traces.poly (h : Traces A k) :
    A.charpoly = X^4 - C k*X^2 + C A.det := by
  have e := (h.map (C : R →+* R[X])).det X
  rw [← RingHom.map_det] at e
  have s : Matrix.scalar (Fin 4) (X : R[X]) = X • (1 : M 4 R[X]) :=
    Algebra.algebraMap_eq_smul_one _
  rw [charpoly,charmatrix,s,e]

theorem Traces.cayley (h : Traces A k) :
    A^4 - k • (A^2) + A.det • (1 : M 4 R) = 0 := by
  have e := aeval_self_charpoly A
  rw [h.poly,map_add,map_sub,map_mul,map_pow,map_pow,aeval_X,aeval_C,aeval_C,
    Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul] at e
  exact e

theorem Traces.squared_det (h : Traces A k) (y : R) :
    (y • (1 : M 4 R) - A^2).det = (y^2-k*y+A.det)^2 := by
  let z := root y
  let U := (base y).mapMatrix A
  have hz : z^2 = base y y := root_sq y
  have f := (h.map (base y)).six z
  have g := (h.map (base y)).six (-z)
  have r : z^4 = base y y ^ 2 := by rw [← hz,← pow_mul]
  have p : (z • (1:M 4 (Radical.Pair y))-U) * ((-z) • (1:M 4 (Radical.Pair y))-U) =
      -((base y y) • (1:M 4 (Radical.Pair y))-U^2) := by
    rw [neg_smul,← hz,sq,sq]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.neg_mul,Matrix.mul_neg,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,smul_sub,smul_neg,smul_smul]
    abel
  change 6*(z • _-U).det = _ at f
  change 6*((-z) • _-U).det = _ at g
  rw [show (-z)^4 = z^4 by ring,neg_sq] at g
  have e := congrArg₂ (· * ·) f g
  dsimp only at e
  rw [mul_mul_mul_comm,← det_mul,p,det_neg,Fintype.card_fin,
    show (-1:Radical.Pair y)^4=1 by ring,one_mul,r,hz,
    mul_mul_mul_comm (6:Radical.Pair y) _ 6] at e
  have hu : U^2 = (base y).mapMatrix (A^2) := (map_pow _ _ _).symm
  have l : (base y).mapMatrix (y • (1:M 4 R) - A^2) = base y y • 1 - U^2 := by
    rw [hu,map_sub,smul_map,map_one]
  have t : base y (6*6*(y • (1:M 4 R)-A^2).det) =
      base y (6*6*(y^2-k*y+A.det)^2) := by
    simp only [map_mul,map_ofNat,map_pow,map_add,map_sub,RingHom.map_det,l]
    rw [sq (base y y ^ 2 - base y k * base y y + ((base y).mapMatrix A).det)]
    exact e
  exact mul_left_cancel₀ (by norm_num : (6:R)*6 ≠ 0) (congrArg Radical.Pair.a t)

end SU8.NewtonFour
