import SU8.DiskReduction
import SU8.SpectrumDisks

/-! The actual integer interpolant determines a family of disks
satisfying every input condition of the ordered search. The
definition here specifies the disks using exact roots. -/
open Matrix SU8.Reply SU8.IsolationDisk SU8.GridInterpolant SU8.Refinement
open SU8.ProxyProgram SU8.PolynomialProgram SU8.Compiler
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

def height (p : ℕ) := H program * width p
def disks (p : ℕ) (R : Input) := reference 294 (height p) (equation (source p R))

attribute [local irreducible] program source
variable {R : Input} {U : Proxy.M 7} {p : ℕ}

theorem positive_height (p : ℕ) : 1 ≤ height p :=
  Nat.mul_pos (Nat.succ_pos _) (by unfold width;omega)

theorem input_data (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    RootScan.Inputs (data program (vector p R)) (source p R)
      (equation (source p R)) (signInput program (vector p R)) (k program) (height p) :=
  preconditions hu h (agrees hu h) (branches hu h) (ready hu h).2.1

theorem complete (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Complete (equation (source p R)) (disks p R) (label (equation (source p R))) := by
  have a := input_data hu h
  have hd := a.degree
  exact reference_spec (by rw [hd];decide) hd (positive_height p) a.width.1

theorem count_disks (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    (disks p R).length ≤ 294 := (reference_count _ _ _).trans_eq (full_degree hu h)

end SU8.ExactTables
