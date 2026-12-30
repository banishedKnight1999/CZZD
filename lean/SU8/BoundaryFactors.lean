import SU8.OutputGate

/-! The transformed operator is a product of two unit Pauli
axes. Fix its signs by taking the first nonzero column of the real tensor. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
open SU8.QuaternionLift (cross perpendicular area cross_cost)
variable {η : Circle}

theorem self_dual (K : Pair) (η : Circle) : RightLayers.dual (gate K η)ᴴ = (gate K η)ᴴ := by
  rw [RightLayers.dual,gate,twist_spin,Matrix.mul_assoc,j_squared,Matrix.mul_one]

theorem end_special (a : K ∈ SU P) (η : Circle) : endPair K η ∈ SU P :=
  Sectors.su_mul (Sectors.su_mul (adj (gate_unit _ _)) a) (adj (gate_unit _ _))

theorem end_dual (s : K = RightLayers.dual K) (η : Circle) :
    endPair K η = RightLayers.dual (endPair K η) := by
  rw [endPair,dual_mul,dual_mul,self_dual,← s,Matrix.mul_assoc]

theorem end_pure (a : K ∈ SU P) (s : K = RightLayers.dual K) (t : K.trace.re=0)
    (η : Circle) : Pure (endPair K η) := by
  obtain ⟨e,f⟩ := result (structure_of a s t) η
  exact pure_of_hermitian (end_special a η) (end_dual s η) (by rw [f];rfl) e

def endGate (x : V 3) := pauliY * mat x

theorem endGate_ok (h : x ⬝ᵥ x=1) : endGate x ∈ SU B ∧ (endGate x)ᵀ = endGate x := by
  have b := unit_mat h
  constructor
  · apply LeftBorder.cert.mpr
    have hy : Un pauliY := by
      ext i j;fin_cases i <;> fin_cases j <;>
        simp [pauliY,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.star_def]
    refine ⟨hy.mul (axis_un b),?_⟩
    rw [endGate,det_mul,b.2]
    simp [pauliY,det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endGate,mat,sigma,pauliY,Matrix.mul_apply,Fin.sum_univ_two]

theorem split_pair (a : K ∈ SU P) (s : K = RightLayers.dual K) (t : K.trace.re=0)
    (η : Circle) :
    J * endPair K η = endGate (rowDir (endPair K η)) ⊗ₖ endGate (columnDir (endPair K η)) := by
  have e := OutputBoundary.split (end_pure a s t η)
  conv_lhs => rhs;rw [e]
  rw [J,tensor,← mul_kronecker_mul];rfl

end SU8.OutputBoundary
