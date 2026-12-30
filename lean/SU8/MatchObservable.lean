import SU8.OrientedFrame
import SU8.CorrelationProof
import SU8.SeventhAxis

/-! The oriented frame and the two nonnegative lengths implement
the extracted observable by one controlled Y rotation. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ControlledBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.RightTilt SU8.LeftBorder
open SU8.OutputBoundary
variable {x y₀ z u v w : V 3} {A X Y W : Pair} {U V' : Single} {r m o : Circle}
def orient (x u : V 3) := frameZX (unitDir x u) (unitDir u x)
def orientD (m : Circle) (v : V 3) := y m * basis (rho m v) (seventh m v)
def pairFrame (m : Circle) (x u v : V 3) := orient x u ⊗ₖ orientD m v

theorem orient_unit (x u : V 3) : orient x u ∈ SU B := frameZX_ok _ _

theorem orientD_unit (m : Circle) (v : V 3) : orientD m v ∈ SU B :=
  su_mul (y_su _) (su_basis _ _)

theorem maps_local (s : SingleTerm W x u v) :
    orient x u * mat (xz (angleK x u)) * (orient x u)ᴴ = mat x := by
  have t := angleK_ok s.norm
  rw [xz,mat_scale,t.1,std_z,Matrix.mul_smul,Matrix.smul_mul,orient,
    mapsZ (dir_unit x u),← decompose_dir]

theorem maps_first (s : SingleTerm W x u v) :
    orient x u * mat (xx (angleK x u)) * (orient x u)ᴴ = mat u := by
  have t := angleK_ok s.norm
  rw [xx,mat_scale,t.2,Matrix.mul_smul,Matrix.smul_mul,orient,
    mapsX (dir_unit x u) (dir_unit u x) (orth_directions s.orth s.norm),← decompose_dir]

theorem matched (s : SingleTerm W x u v) (m : Circle) :
    W = (pairFrame m x u v * sy (angleK x u)) * ZI *
      (pairFrame m x u v * sy (angleK x u))ᴴ := by
  have e : W = pairFrame m x u v * (sy (angleK x u) * ZI * (sy (angleK x u))ᴴ) *
      (pairFrame m x u v)ᴴ := by
    rw [sy_shape,pairFrame,shape_move (uu (orient_unit _ _)) (uu (orientD_unit _ _)),
      shape,OutputBoundary.tensor,push_mat (uu (orient_unit _ _)),push_mat (uu (orient_unit _ _)),
      push_mat (uu (orientD_unit _ _)),maps_local s,maps_first s,std_z,orientD,
      ← axis_restored m s.right]
    exact s.eq
  rw [e,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem orient_cost {a b : Samples → V 3} (p : Ok live a) (q : Ok live b) :
    Ok live (fun d => orient (a d) (b d)) := by
  have u := free_cost (mat_cost (unitDir_cost p q))
  have w := u.cov (mat_cost (unitDir_cost q p))
  exact u.mul (Ok.sqrtPhase (selectable problem8) (w.cell 0 1).argument).rotZ

end SU8.ControlledBasis
