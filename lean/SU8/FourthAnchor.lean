import SU8.FourthRecovery
import SU8.FourthConjugate
import SU8.FourthPlus
import SU8.FourthMinus
import SU8.PackedValues

/-! The product of the two complex quartic resultants is reduced
by the two distinct maps from the Gaussian integers to F₁₀₀₉. -/
open Polynomial SU8.Residue SU8.Residue.Code SU8.TransferK SU8.FixedProxy
open SU8.FourthTable SU8.PackedLane SU8.ResidueData
open SU8.ProxySymbols SU8.ProxyResidue
noncomputable section
namespace SU8.FourthForm
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1100

theorem holomorphic : resultant X₀ = (L Ah).value := by
  apply interpolate plus X₀ _ _ Ah_profile.1 Plus.plus_grid
  rw [plus_table]
  ext i j
  exact anchor_entry i j

theorem antiholomorphic : resultant Y₀ = (L Ahbar).value :=
  interpolate minus Y₀ _ (actual minus Y₀ conjugate_grid) Ahbar_profile.1 Minus.minus_grid

theorem both : (L Ah).value * (L Ahbar).value = (L AA).value := by
  have h : ((L Ah).value * (L Ahbar).value).natDegree ≤ 24 :=
    natDegree_mul_le.trans (Nat.add_le_add Ah_profile.1.le Ahbar_profile.1.le)
  apply unique (h.trans_lt (by decide)) (AA_profile.1.symm ▸ (by decide : 24 < PackedLane.size))
  rw [map_mul,save_L _ (by decide),save_L _ (by decide),save_L _ (by decide)]
  apply PackedLane.Word.ext
  decide +kernel

def polynomial := resultant (ProxySymbols.matrix vars false)
def pair := norm polynomial

theorem pair_degree : pair.natDegree ≤ 24 := norm_degree _

theorem pair_map {d : K} (hd : d ≠ 0) : pair.map (atResidue d) = (L AA).value := by
  rw [pair,polynomial,norm_map (atResidue d) 469 (by decide) (degree _),
    resultant_map,resultant_map,read_pos,read_pos,(ProxySymbols.anchor hd).1,
    (ProxySymbols.anchor hd).2,holomorphic,antiholomorphic,both]

end SU8.FourthForm
