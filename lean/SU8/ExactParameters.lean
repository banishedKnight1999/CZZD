import SU8.LongerRow

/-! Fix the two output signs by the longer-row rule. This
changes neither the gate nor the algebraic cost estimate. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Emission
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.ExteriorPhase
def canonical (g : QIS63) : QIS63 :=
  { g with outY := fromRow g.outY g.outY, outZ := fromRow g.outY g.outZ }

theorem canonical_program (g : QIS63) (i : ℕ) :
    program (widen (canonical g)) true i = program (widen g) true i := by
  have h (j : ℕ) : localLetter (widen (canonical g)) j = localLetter (widen g) j := by
    have a : Reconstruct.first (widen (canonical g)) j = Reconstruct.first (widen g) j := by
      simp only [Reconstruct.first,widen,canonical,unchanged]
    rw [localLetter,localLetter,a];rfl
  induction i with
  | zero => rw [program,program,h]
  | succ i ih => rw [program,program,ih,slice,slice,h];rfl

theorem canonical_exact (g : QIS63) : decode (canonical g) = decode g := by
  rw [decode,decode,canonical_program]

variable {x y : Samples → Circle}
theorem fromRow_cost (a : Ok live x) (b : Ok live y) :
    Ok live (fun d => fromRow (x d) (y d)) := by
  have m := a.val.im
  have r := a.val.re
  have t := Reg.branch ((m.pow 2).le (r.pow 2)) r m
  exact Ok.branch (t.lt (Reg.zero live)) (Ok.subtype b.val.neg) b

def exactValues (d : Samples) := canonical (parameters d)

theorem exactValues_cost : Computed exactValues :=
  let a := parameters_cost
  ⟨a.in1,a.mid3,a.out2,a.out3,a.v2,a.v3,fromRow_cost a.outY a.outY,fromRow_cost a.outY a.outZ,
    a.y6,a.y7,a.p12,a.p13,a.p23⟩

theorem exactValues_eq (d : Samples) : decode (exactValues d) = revisedGate d :=
  (canonical_exact _).trans (parameters_exact d)

end SU8.Emission
