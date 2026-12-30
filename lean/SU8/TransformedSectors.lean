import SU8.RecoveredObservable

/-! Extract the two control sectors by reading the diagonal
blocks of the transformed matrix. The other two blocks vanish. -/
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
def trans (A : Pair) := transform (adjust A) (m6Angle A) (o6 A) (r6 A) (n7 A) (k7 A)
def assembled (A : Pair) := enter A * leave A
def branch0 (A : Pair) := part (assembled A) 0 0
def branch1 (A : Pair) := part (assembled A) 1 1

theorem product_eq (A : Pair) : fxPair * assembled A = A * trans A := by
  have e : fxPair * ((1:Single) ⊗ₖ y (m6Angle A)) = fx ⊗ₖ y (m6Angle A) := by
    rw [fxPair,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [assembled,enter,pre,leave,trans,transform,← e]
  simp only [← Matrix.mul_assoc,fxPair_unit.right,Matrix.one_mul]
  simp only [Matrix.mul_assoc,basis,y]

theorem diag_eq (h : A ∈ SU P) :
    assembled A = Sectors.blk (branch0 A) (branch1 A) := by
  obtain ⟨T,U,b⟩ := intertwine (enter_unit h) (leave_unit A) (align h)
  simp [branch0,branch1,assembled,b,part_blk]

theorem extracted (h : A ∈ SU P) :
    A * transform (adjust A) (m6Angle A) (o6 A) (r6 A) (n7 A) (k7 A) =
      (fx ⊗ₖ (1:Single)) * Sectors.blk (branch0 A) (branch1 A) := by
  change A * trans A = fxPair * _
  rw [← product_eq,diag_eq h]

variable {D : Samples → Pair}

theorem fxPair_cost : Ok live (fun _ => fxPair) := fx_cost.kron (Ok.one live Single)
theorem pre_cost (b : Ok live D) : Ok live (fun j => pre (D j)) :=
  (fxPair_cost.adj.mul b).mul fxPair_cost

theorem initial_cost (b : Ok live D) : Ok live (fun j => initial (D j)) :=
  ((pre_cost b).adj.mul (ZI_cost live)).mul (pre_cost b)

theorem change_cost (b : Ok live D) : Ok live (fun j => change (D j)) :=
  fx_cost.kron (sixth_cost (initial_cost b)).rotY.frame

theorem recovered_cost (b : Ok live D) : Ok live (fun j => recovered (D j)) :=
  ((change_cost b).mul (reduced_cost (initial_cost b))).mul (change_cost b).adj

theorem adjust_cost (b : Ok live D) : Ok live (fun j => adjust (D j)) :=
  fx_cost.adj.mul (orient_cost (aVec_cost (recovered_cost b)) (cVec_cost (recovered_cost b)))

theorem enter_cost (b : Ok live D) : Ok live (fun j => enter (D j)) := by
  have t := initial_cost b
  exact ((pre_cost b).mul ((Ok.one live Single).kron (sixth_cost t).rotY.frame)).mul
    (GateRun.zz_cost (omega_cost t))

theorem leave_cost (b : Ok live D) : Ok live (fun j => leave (D j)) := by
  have t := sixth_cost (initial_cost b)
  have g := recovered_cost b
  have q := dVec_cost g
  exact ((adjust_cost b).kron ((rho_cost t q).basis (seventh_cost t q))).mul
    (sy_cost (angleK_cost (aVec_cost g) (cVec_cost g)))

theorem assembled_cost (b : Ok live D) : Ok live (fun j => assembled (D j)) :=
  (enter_cost b).mul (leave_cost b)

end SU8.ControlledBasis
