import SU8.CSDPullback
import SU8.PhaseCoordinates

/-! Convert the chosen input column and output slope to the
single-qubit frames in the three-wire word. -/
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

def initial (d : Samples) : Reconstruct.Full :=
  ⟨(conj (upperSpin (axis d)),conj (lowerSpin (axis d))),by
    simp only [Complex.normSq_conj]
    exact spin_normal (column_ok (axis d)).1⟩

def finalY (d : Samples) := Reconstruct.flip (turnY d)

theorem initial_cost : Ok live initial :=
  Ok.subtype (upper_cost.conj.pair lower_cost.conj)

theorem finalY_cost : Ok live finalY := turnY_cost.flipC

theorem initial_eq (d : Samples) :
    toGate (frameX d)ᴴ = front (frame (initial d)) := by
  rw [frameX,columnFrame,spin_adj,spin_tensor]
  simp only [front,frame,initial,map_neg,neg_neg]

theorem finalY_eq (d : Samples) :
    toGate (frameY d)ᴴ = front (frame (rotY (finalY d))) :=
  real_output (turnY d)

def sourceGate (d : Samples) := toGate (source8 d)

theorem source_eq (d : Samples) :
    sourceGate d = (target d).submatrix PhysicalAudit.index PhysicalAudit.index := Compiler.standard _

theorem source_special (d : Samples) : sourceGate d ∈ Word.SU T := by
  obtain ⟨U,a,b⟩ := d.2.property.2
  rw [source_eq]
  exact PhysicalAudit.relabel PhysicalAudit.index
    (Compiler.special (Encoding.normalize (Reply.certified_proxy a b).1.1))

end SU8.CompilerRun
