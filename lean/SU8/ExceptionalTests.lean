import SU8.ComplexTables

/-! The four exclusion tests for the local expansion are fixed
congruences. The leading coefficient of Q E survives reduction. -/
open Polynomial SU8.ExactTables SU8.IntegralProjections SU8.BranchOrders
open SU8.Residue SU8.IntegralTransfer SU8.ReducedTransfer
noncomputable section
namespace SU8.ComplexTables
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

variable {x : ExactTables.Vector} {z : ℂ}

theorem exception_not (h : Line x)
    (hz : eval z ((system x).Q*(system x).E) = 0)
    {f : ℤ[X]} {l : List ℕ} (hf : f.map modP = (Code.L l).value)
    (hc : IsCoprime (Code.L ResidueData.R).value (Code.L l).value) :
    eval z (extC (f.map rat)) ≠ 0 := by
  rw [← r] at hz
  have a := h.agrees
  have k := lift_coprime _ f modP a.leading.2.2 (by rw [a.product,hf];exact hc)
  exact Algorithm.no_common_zero (k.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))) hz

def weight : ℤ[X] := X^2+C 4

theorem weight_map : weight.map modP = (Code.L ResidueData.W).value := by
  simp only [weight,Code.L,Code.value,ResidueData.W,series,Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
    map_ofNat,map_one,map_zero,Polynomial.map_zero]
  simp
  ring

theorem good (h : Line x) : (system x).Good := by
  obtain ⟨hb,hq,hd,hn,hz⟩ := degrees x
  refine ⟨hb,hq,hd,hn,hz,?_,?_⟩
  · rw [← q,← e,extC,extC,← Polynomial.map_mul]
    exact h.agrees.simple.map
  intro z hv
  rw [← leading_term,← j,← n]
  refine ⟨exception_not h hv (h.map leading_map) ResidueData.coprime_R_Lam,
    exception_not h hv (h.map discriminant_map) ResidueData.coprime_R_Disc,
    exception_not h hv (h.map length_map) ResidueData.coprime_R_X2,?_⟩
  have a := exception_not h hv weight_map ResidueData.coprime_R_W
  simpa [extC,weight] using a

end SU8.ComplexTables
