import SU8.PauliVector

/-! For a scalar rotation the first projected unit vector
perpendicular to the prescribed vector fixes the otherwise free axis. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PauliVector
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.FrameChoice SU8.RealBasis SU8.RightPlane SU8.RightTilt
open scoped Classical
variable {x y : V 3} {H U : Single}
def cosine (U : Single) := (U 0 0).re
def sine (U : Single) := len (spinVec U)
def direction (U H : Single) :=
  if spinVec U = 0 then QuaternionLift.tangent (vec H) else normalized (spinVec U)
def along (U H : Single) := mat (direction U H)
def phase (U : Single) := argument ((cosine U : ℂ)+(sine U : ℂ)*Complex.I)

theorem unit_angle (u : U ∈ SU B) : cosine U ^ 2 + sine U ^ 2 = 1 := by
  have h := (RegularShift.components_ok u).1
  rw [sine,len_sq]
  simp [Junction.dot,RegularShift.components,Fin.sum_univ_four] at h
  simp [cosine,dotProduct,Fin.sum_univ_three,spinVec,sq]
  linarith

theorem phase_eq (u : U ∈ SU B) :
    (phase U).val = (cosine U : ℂ)+(sine U : ℂ)*Complex.I := by
  have h := recover_argument ((cosine U:ℂ)+(sine U:ℂ)*Complex.I)
  rwa [realCircle _ _ (unit_angle u),Complex.ofReal_one,mul_one] at h

theorem along_axis (U H : Single) : Axis (along U H) := by
  apply unit_mat
  unfold direction; split
  · exact (QuaternionLift.tangent_properties _).2
  exact normalized_unit (by assumption)

theorem turn_eq (u : U ∈ SU B) (H : Single) :
    U = turn (cosine U) (sine U) (along U H) := by
  have v : mat (spinVec U) = (sine U:ℂ) • along U H := by
    unfold along direction
    split
    · rename_i t
      ext i j;fin_cases i <;> fin_cases j <;> simp [mat,sigma,sine,t,len]
    exact factor _
  refine (vec_spin u).trans ?_
  rw [v,RightTilt.turn,RightTilt.turn,smul_smul,Complex.ofReal_one,one_mul,mul_comm Complex.I]
  rfl

theorem orthogonal (u : U ∈ SU B) (v : Vec H)
    (p : (trace (U * H)).im = 0) : trace (along U H * H) = 0 := by
  by_cases t : spinVec U = 0
  · have a := (QuaternionLift.tangent_properties (vec H)).1
    conv_lhs => arg 1; rhs; rw [← vec_eq v]
    rw [along,trace_mul,direction,if_pos t,dotProduct_comm,a,Complex.ofReal_zero,mul_zero]
  have b := trace_real (along_axis U H).1 v
  have a := len_pos t
  have e := turn_eq u H
  rw [e] at p
  simp only [RightTilt.turn,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,v.2,
    smul_zero,zero_add,smul_eq_mul] at p
  simp [b] at p
  exact Complex.ext (p.resolve_left a.ne') b

end SU8.PauliVector
