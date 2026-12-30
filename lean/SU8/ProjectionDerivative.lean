import SU8.ProjectionValues

/-! The discriminant test uses the actual formal derivative of
the cubic. Its z-degree bound includes the leading factor. -/
open Polynomial SU8.Residue SU8.PackedCubic SU8.PackedLane SU8.PackedFactors
open SU8.ProxySymbols SU8.ProxyResidue SU8.AnchorEquations SU8.CubicRing
open SU8.MarkerChecks SU8.PackedRecovery SU8.Weight SU8.ResultantDegree
noncomputable section
namespace SU8.ProjectionValues
set_option maxHeartbeats 1400000
set_option maxRecDepth 46000
set_option exponentiation.threshold 1100

def slope := emb relation b₁ + (emb relation b₂ * 2)*PackedCubic.c +
  (emb relation b₃ * 3)*PackedCubic.c^2

theorem checkSlope : b₃^2 * fastNorm slope = word ResidueData.Disc (by decide) := by
  apply PackedLane.Word.ext
  decide +kernel

attribute [local irreducible] plus minus includeK relation PackedLane.prodCode PackedLane.sumCode
attribute [local irreducible] symbolic vars b₃ b₂ b₁ b₀

theorem der_deg : (derivative symbolic.b).natDegree ≤ 2 :=
  (natDegree_derivative_le _).trans (Nat.sub_le_sub_right (input_degree bound.b) 1)

theorem der_weight : weighted 2 4 1 (derivative symbolic.b).coeff := by
  intro i hi
  rw [coeff_derivative]
  have e : (i:A[X]) + 1 = C ((i:A)+1) := by simp
  rw [e,mul_comm]
  apply (natDegree_C_mul_le _ _).trans
  have a := offset (m:=3) (k:=3) bound.b (i+1) (by omega)
  omega

variable {d : K}

theorem slope_value (hd : d ≠ 0) : read d (derivative symbolic.b) = slope := by
  rw [read_eq]
  have hh : ((derivative symbolic.b).map (cut d)).natDegree < 3 :=
    Nat.lt_succ_of_le (natDegree_map_le.trans der_deg)
  change eval₂ _ _ _ = _
  rw [eval₂_eq_sum_range' _ hh]
  obtain ⟨_,u,v,w⟩ := recover hd
  change cut d (symbolic.b.coeff 1) = b₁ at u
  change cut d (symbolic.b.coeff 2) = b₂ at v
  change cut d (symbolic.b.coeff 3) = b₃ at w
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,coeff_map,coeff_derivative,
    map_mul,map_add,map_natCast,map_one,Nat.cast_zero,Nat.cast_one,u,v,w,pow_zero,pow_one,mul_one]
  norm_num [slope,PackedCubic.c]

theorem disc_eq (hd : d ≠ 0) :
    save ((resultant 2 (derivative symbolic.b)).map (atResidue d)) =
    word ResidueData.Disc (by decide) :=
  (evaluate hd (by decide) der_deg (slope_value hd)).trans checkSlope

end SU8.ProjectionValues
