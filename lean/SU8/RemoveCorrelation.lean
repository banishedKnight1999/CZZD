import SU8.ThirdGate
import SU8.LastBlock

/-! Conjugation by the computed boundary rotation eliminates
the two-wire term. Read the remaining axis from the resulting matrix. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ThirdLayer
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.LeftBorder SU8.AdjustInput
open SU8.OutputBoundary (xiL xiL_cost)
variable {A U V₀ H : Single} {x : V 3}
def innerM (d : Samples) := (ER d)ᴴ * afterM d
def localObs (d : Samples) :=
  innerM d * LastBlock.first (axisB d) * (innerM d)ᴴ
def thirdAxis (d : Samples) : Single :=
  (localObs d).submatrix (fun i => (i,0)) (fun i => (i,0))

theorem innerM_ok (d : Samples) : innerM d ∈ SU P :=
  Sectors.su_mul (su_adj (ER_special d)) (afterM_ok d)

theorem rotate_back (d : Samples) :
    localObs d = (ER d)ᴴ * (vectorV d ⊗ₖ (1:Single) + axisD d ⊗ₖ vectorW d) * ER d := by
  rw [localObs,innerM,LastBlock.first,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc (ER d)ᴴ (afterM d),Matrix.mul_assoc (ER d)ᴴ,
    (transport_ok d).2.2.2.2]

theorem axis_formula (d : Samples) :
    let U := localFrame d
    let q := readQ (nEntry d) (vEntry d) (cR d)
    localObs d = (U * bare q * Uᴴ) ⊗ₖ (1:Single) := by
  have v := (restore_eq (localFrame_unit d) (vEntry_eq d)).symm
  have f := tensor_unit (localFrame_unit d) (basis_unit (etaR d) (tR d))
  rw [rotate_back,v,localFrame_z,w_ok,← restore_effect (basis_unit (etaR d) (tR d)),ER_eq,
    restore_motion f,zR,cancellation,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,(basis_unit _ _).right]

theorem axis_pair (d : Samples) :
    Axis (thirdAxis d) ∧ localObs d = LastBlock.first (thirdAxis d) := by
  let q := readQ (nEntry d) (vEntry d) (cR d)
  have h : thirdAxis d = localFrame d * bare q * (localFrame d)ᴴ := by
    ext i j
    simp only [thirdAxis,submatrix_apply,axis_formula,kroneckerMap_apply,one_apply_eq,
      mul_one,q]
  have g : Un (localObs d) :=
    let f := un_of_su (innerM_ok d)
    (f.mul (LastBlock.f_unit (axisB_ok d))).mul f.adj
  rw [axis_formula] at g
  rw [h]
  refine ⟨RightPlane.axis_unit ?_ g,axis_formula d⟩
  have hj : (bare q)ᴴ = bare q := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [bare,Complex.star_def]
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hj,Matrix.mul_assoc]
  rw [trace_mul_cycle,show (localFrame d)ᴴ * localFrame d = 1 from localFrame_unit d,
    Matrix.one_mul]
  simp [bare,trace,Fin.sum_univ_two]

theorem innerM_cost : Ok live innerM := ER_cost.adj.mul afterM_cost
theorem thirdAxis_cost : Ok live thirdAxis :=
  ((innerM_cost.mul (axisB_cost.kron (Ok.one live Single))).mul innerM_cost.adj).submatrix
    (fun i => (i,0)) (fun i => (i,0))

end SU8.ThirdLayer
