import SU8.CSDShift

/-! The compiler computes the input blocks by the adjoint formula.
Both off-diagonal blocks vanish even at a repeated eigenvalue. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

def middle (d : Samples) := Fiber.core (centerC d) (centerS d)
def forwards (d : Samples) := diag2 (A0 d) (A1 d) * middle d
def backwards (d : Samples) := (forwards d)ᴴ * turned d
def B0 (d : Samples) := (backwards d).toBlocks₁₁
def B1 (d : Samples) := (backwards d).toBlocks₂₂

theorem middle_cost : Ok live middle :=
  Ok.blocks centerC_cost centerS_cost.neg centerS_cost centerC_cost

theorem forwards_cost : Ok live forwards :=
  (Ok.blocks A0_cost (Ok.zero live M4) (Ok.zero live M4) A1_cost).mul middle_cost

theorem backwards_cost : Ok live backwards := forwards_cost.adj.mul turned_cost

theorem B0_cost : Ok live B0 := backwards_cost.submatrix Sum.inl Sum.inl
theorem B1_cost : Ok live B1 := backwards_cost.submatrix Sum.inr Sum.inr

theorem back_formula (d : Samples) :
    backwards d = (middle d)ᴴ * diag2 (A0 d)ᴴ (A1 d)ᴴ * turned d := by
  rw [backwards,forwards,conjTranspose_mul,diag_adj]

theorem forward_unit (d : Samples) : Un (forwards d) := by
  obtain ⟨r⟩ := reference d
  rw [forwards,middle,r.center.1,r.center.2]
  exact (diag_unitary.mpr ⟨(A0_spectrum d).1,A1_unit d⟩).mul (CSD.reference_cs _).unitary

theorem Reference.forward {d : Samples} (r : Reference d) :
    forwards d = diag2 r.A r.B * Fiber.core (Polar.C r.u) (Polar.S r.u) *
      diag2 r.move r.move := by
  rw [forwards,middle,← r.first,r.second,← diag_prod,Matrix.mul_assoc,r.central,
    r.center.1,r.center.2,Matrix.mul_assoc]

theorem Reference.back {d : Samples} (r : Reference d) :
    backwards d = diag2 (r.moveᴴ*r.P) (r.moveᴴ*r.Q) := by
  let W := diag2 r.A r.B * Fiber.core (Polar.C r.u) (Polar.S r.u)
  have hw : Un W := (diag_unitary.mpr ⟨r.ha,r.hb⟩).mul (CSD.reference_cs _).unitary
  rw [backwards,r.forward,r.eq,conjTranspose_mul,diag_adj,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Wᴴ W,show Wᴴ*W = 1 from hw,Matrix.mul_one,diag_prod]

theorem back_ok (d : Samples) :
    Un (B0 d) ∧ Un (B1 d) ∧ backwards d = diag2 (B0 d) (B1 d) := by
  obtain ⟨r⟩ := reference d
  rw [B0,B1,r.back]
  exact ⟨r.move_unit.adj.mul r.hp,r.move_unit.adj.mul r.hq,rfl⟩

theorem turned_decomposition (d : Samples) :
    turned d = diag2 (A0 d) (A1 d) * middle d * diag2 (B0 d) (B1 d) := by
  change turned d = forwards d * _
  rw [← (back_ok d).2.2,backwards,← Matrix.mul_assoc,(forward_unit d).right,Matrix.one_mul]

theorem source_decomposition (d : Samples) :
    source8 d = (frameY d)ᴴ * (diag2 (A0 d) (A1 d) * middle d * diag2 (B0 d) (B1 d)) *
      (frameX d)ᴴ :=
  cancel_frames _ (turned d) _ _ (roll_unit (turnY d)) (column_ok (axis d)).1 rfl |>.trans
    (by rw [turned_decomposition d]; rfl)

end SU8.CompilerRun
