import SU8.MiddleAngles
import SU8.EndFrames

/-! Exact three-wire identity with the computed frames, blocks
and phases. The reference angles occur only in the correctness proof. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

open SU8.Reconstruct SU8.Word SU8.CenterBridge

def Reference.reduction {d : Samples} (r : Reference d) :
    Reduction (sourceGate d) AxisTheorem.generators where
  l := packet (rotY (finalY d))
  r := packet (initial d)
  u := r.u
  A := A0 d
  B := A1 d
  R := B0 d
  S := B1 d
  p := centerP d
  q := centerQ d
  ha := (A0_spectrum d).1
  hb := A1_unit d
  hr := (back_ok d).1
  hs := (back_ok d).2.1
  ad := r.ad
  bc := r.bc
  zero := relative_zero d
  pairs := r.pairs
  eq := by
    have e := source_decomposition d
    rw [CompilerRun.middle,r.center.1,r.center.2] at e
    have cp : toGate (Fiber.core (Polar.C r.u) (Polar.S r.u)) =
        Reconstruct.center (phasesOf r.u) := core_center r.u
    simpa only [sourceGate,toGate_mul,initial_eq,finalY_eq,packet_eval,diag_ctrl,cp,
      Matrix.mul_assoc] using congrArg toGate e

def combineBlocks (d : Samples) (R : Reconstruct.D) :=
  front (frame (rotY (finalY d))) * ctrl (pairGate (A0 d)) (pairGate (A1 d)) *
    decode (centralCode (centerP d) (centerQ d)) *
    ctrl R (pairGate (B1 d)) * front (frame (initial d))

theorem computed_source (d : Samples) : sourceGate d = combineBlocks d (pairGate (B0 d)) := by
  obtain ⟨r⟩ := reference d
  simpa only [Reference.reduction,packet_eval,combineBlocks] using r.reduction.normalized

theorem determinant_product (d : Samples) :
    (A0 d).det * (A1 d).det * ((B0 d).det * (B1 d).det) = 1 := by
  obtain ⟨r⟩ := reference d
  exact r.reduction.determinants (source_special d)

end SU8.CompilerRun
