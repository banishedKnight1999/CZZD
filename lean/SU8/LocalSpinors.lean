import SU8.ImaginaryAction

/-! Evaluate both local gates. Either square root gives the
same tensor. The implementation selects the earlier square root. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
def spinor (z : ℂ) (n : V 3) := quat z.re (z.im*n 0) (z.im*n 1) (z.im*n 2)

def spinPhase (T : Pair) (h : IsLocal T) : Circle :=
  sqrtPhase ⟨plane (imaginaryAction T) (fixedAxis T h),plane_unit h⟩

def secondGate (T : Pair) (h : IsLocal T) :=
  spinor (spinPhase T h).val (fixedAxis T h)

def firstGate (T : Pair) (h : IsLocal T) := image T 1 * secondGate T h

theorem spinor_su (z : Circle) (h : n ⬝ᵥ n = 1) : spinor z.val n ∈ SU B := by
  have b := ParamLine.norm_axis z
  apply quat_su
  rw [dotProduct,Fin.sum_univ_three] at h
  linear_combination b + z.val.im^2*h

theorem spinor_neg (z : ℂ) (n : V 3) : spinor (-z) n = -spinor z n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinor,quat,spin] <;> ring

theorem spinor_value (h : unitVec r) (p : rot r *ᵥ n = n) (q : n ⬝ᵥ n = 1) :
    spinor (parameter r n) n = quatW r := by
  have v (j : Fin 3) : along r n * n j = r j.succ := congrFun (axial_tail h p q).symm j
  simp [spinor,parameter,v,quatW]

variable {T : Pair}

theorem second_sign (h : IsLocal T) (a : imaginaryAction T = rot r) (b : unitVec r) :
    secondGate T h = quatW r ∨ secondGate T h = -quatW r := by
  have p : imaginaryAction T *ᵥ fixedAxis T h = fixedAxis T h ∧
      fixedAxis T h ⬝ᵥ fixedAxis T h = 1 := axis_properties (fixed_exists h)
  have e : (spinPhase T h).val * (spinPhase T h).val =
      plane (imaginaryAction T) (fixedAxis T h) := sqrtPhase_square _
  rw [a] at p e
  rw [← parameter_square b p.1 p.2,← sq,← sq] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with t|t
  · left;rw [secondGate,t,spinor_value b p.1 p.2]
  right;rw [secondGate,t,spinor_neg,spinor_value b p.1 p.2]

theorem second_su (h : IsLocal T) : secondGate T h ∈ SU B :=
  spinor_su _ (axis_properties (fixed_exists h)).2

theorem first_su (h : IsLocal T) : firstGate T h ∈ SU B := by
  apply Sectors.su_mul _ (second_su h)
  obtain ⟨A,B',a,b,e⟩ := h
  rw [e,local_action b,Matrix.mul_one]
  exact Sectors.su_mul a (Sectors.su_adj b)

theorem restore (h : IsLocal T) : T = firstGate T h ⊗ₖ secondGate T h := by
  obtain ⟨A,B',a,b,e⟩ := id h
  obtain ⟨r,u,g⟩ := quatW_exists b
  have k : imaginaryAction T = rot r := by rw [e,g,imaginary_action a u]
  have p : image T 1 * quatW r = A := by
    rw [e,local_action b,Matrix.mul_one,← g,Matrix.mul_assoc,show B'ᴴ*B'=1 from Sectors.un_of_su b,
      Matrix.mul_one]
  unfold firstGate
  rcases second_sign h k u with t|t
  · rw [t,p,← g,e]
  rw [t,Matrix.mul_neg,p,← g,e]
  ext i j
  simp [kroneckerMap_apply]

end SU8.QuaternionLift
