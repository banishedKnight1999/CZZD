import SU8.AssembleMarker
import SU8.ProjectionValues

/-! All three marker resultants come from the same pair of
integral columns, including the factor in the squared equation. -/
open Polynomial SU8.Residue SU8.PackedCubic SU8.PackedLane SU8.PackedFactors
open SU8.ProxySymbols SU8.ProxyResidue SU8.CoreEquations SU8.AnchorEquations
open SU8.PackedMarker SU8.MarkerChecks SU8.MarkerValues SU8.PackedRecovery SU8.Weight
noncomputable section
namespace SU8.ProjectionValues
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100
attribute [local irreducible] plus minus includeK relation PackedLane.prodCode PackedLane.sumCode
attribute [local irreducible] symbolic vars b₃ b₂ b₁ b₀ productValue linearPart zeroPart

variable {d : K}

theorem columns (hd : d ≠ 0) :
    read d symbolic.p₀ = zeroPart ∧ read d symbolic.p₁ = linearPart := by
  have h : avg left.p₀ right.p₀ = zeroPart ∧ avg left.p₁ right.p₁ = linearPart := by
    have h := AssembleMarker.polar
    simp only [a,b,PackedMarker.positive,PackedMarker.negative,fastSystem_eq] at h
    exact h
  exact ⟨(components hd).2.2.1.trans h.1,(components hd).2.2.2.trans h.2⟩

theorem q_value (hd : d ≠ 0) : read d symbolic.q = productValue := by
  have l : left.q = SparseMarker.Q plus := rfl
  have r : right.q = SparseMarker.Q minus := rfl
  apply (components hd).1.trans
  rw [PackedFactors.q,l,r,q_plus,q_minus,avg_self]

theorem p_eq (hd : d ≠ 0) :
    save ((resultant 72 (squared (raw vars))).map (atResidue d)) =
      word ResidueData.Pi0 (by decide) := by
  have e : read d (squared (raw vars)) = zeroPart^2-productValue*linearPart^2 := by
    simp only [squared,← show symbolic = values (raw vars) by rw [symbolic]]
    rw [map_sub,map_mul,map_pow,map_pow,(columns hd).1,(columns hd).2,q_value hd]
  exact (evaluate hd (by decide) (input_degree (square_bound _)) e).trans checkProjection

theorem constant_eq (hd : d ≠ 0) :
    save ((resultant 36 symbolic.p₀).map (atResidue d)) = word ResidueData.T0 (by decide) :=
  (evaluate hd (by decide) (input_degree bound.p₀) (columns hd).1).trans checkConstant

theorem linear_eq (hd : d ≠ 0) :
    save ((resultant 34 symbolic.p₁).map (atResidue d)) = word ResidueData.T1 (by decide) :=
  (evaluate hd (by decide) (input_degree bound.p₁) (columns hd).2).trans checkLinear

end SU8.ProjectionValues
