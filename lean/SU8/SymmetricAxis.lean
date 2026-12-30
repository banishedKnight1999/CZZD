import SU8.SymmetricHalf

/-! The chosen direction has no Y component. Symmetry also
holds for the canonical choice at either scalar matrix. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputSplit
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U H : Single} {z : Circle}
theorem off_diag (h : U ∈ SU B) (s : Uᵀ=U) : (U 0 1).re = 0 := by
  have a := congrArg (fun A : Single => (A 0 1).re) s
  have b := congrArg (fun A : Single => (A 1 0).re) (Sectors.spin_form h)
  simp [spin,Complex.star_def] at a b
  linarith

theorem axis_horizontal (h : U ∈ SU B) (s : Uᵀ=U) :
    PauliVector.direction U pauliY 1 = 0 := by
  unfold PauliVector.direction
  split
  · have e := (QuaternionLift.tangent_properties (vec pauliY)).1
    simpa [vec,pauliY,dotProduct,Fin.sum_univ_three] using e
  simp [normalized,spinVec,off_diag h s]

theorem root_transpose (h : U ∈ SU B) (s : Uᵀ=U) : (root U)ᵀ = root U := by
  have b : (along U pauliY)ᵀ = along U pauliY := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [along,mat,sigma,axis_horizontal h s]
  simp only [root,around,RightTilt.turn,transpose_add,transpose_smul,transpose_one,b]

end SU8.OutputSplit
