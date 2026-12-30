import SU8.PolarFactors
import SU8.ExceptionalFiber

/-! The symmetric commutator on a selected branch. The two orientations
differ by sign, so either invertible block gives the regular estimate. -/
open Matrix SU8.PolarPolynomial SU8.QuadraticFour SU8.ExteriorPair SU8.BranchSeries
noncomputable section
namespace SU8.PolarFactors
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

instance : CharZero S where
  cast_injective a b h := by
    have e := congrArg at0 h
    rw [map_natCast,map_natCast] at e
    exact_mod_cast e

variable {A B : M 3 S} {s q i ρ d : S} {K J : M 4 S}

theorem half_mul : c (1/2) * (2:S) = 1 := by
  simpa only [map_mul,map_ofNat,map_one] using congrArg c (show (1:ℂ)/2*2=1 by norm_num)

theorem commute (h : d • B = q • Aᵀ) :
    d • sym A B = q • (A*Aᵀ-Aᵀ*A) := by
  have e : d • (A*B-B*A) = q • (A*Aᵀ-Aᵀ*A) := by
    rw [smul_sub,← Matrix.mul_smul,← Matrix.smul_mul d B A,h,Matrix.mul_smul,
      Matrix.smul_mul,smul_sub]
  have v : (A*Aᵀ-Aᵀ*A)ᵀ = A*Aᵀ-Aᵀ*A := by
    rw [transpose_sub,transpose_mul,transpose_mul,transpose_transpose]
  rw [sym,smul_comm d,smul_add,← transpose_smul,e,transpose_smul,v,← two_smul S,
    smul_smul,half_mul,one_smul]

theorem commute_det (h : d • B = q • Aᵀ) :
    d^3 * (sym A B).det = q^3 * GramDrop.G A := by
  have e := congrArg Matrix.det (commute h)
  rw [det_smul,det_smul,Fintype.card_fin] at e
  exact e

structure Sheet (K J : M 4 S) (s q : S) : Prop where
  left : Law (J*K) s q
  right : Law (K*J) s q
  product : q ≠ 0
  difference : s^2-4*q ≠ 0

theorem Sheet.swap (h : Sheet K J s q) : Sheet J K s q :=
  ⟨h.right,h.left,h.product,h.difference⟩

def test (i : S) (K J : M 4 S) (s ρ : S) :=
  (sym (N i (L K J s ρ)) (N i (L J K s ρ))).det

theorem test_swap (i : S) (K J : M 4 S) (s ρ : S) :
    test i J K s ρ = -test i K J s ρ := by
  have e (A B : M 3 S) : sym B A = -sym A B := by
    rw [sym,sym,← neg_sub (A*B),transpose_neg,← neg_add,smul_neg]
  rw [test,test,e,det_neg,Fintype.card_fin]
  ring

theorem Sheet.regular (h : Sheet K J s q) (hi : i^2 = -1) (hr : ρ^2 = q)
    (hk : at0 K.det ≠ 0) (hl : (at0.mapMatrix (L K J s ρ)).rank ≤ 2)
    {j : ℕ} (ho : PowerSeries.order q = ↑j) : RegularMarker (test i K J s ρ) j := by
  refine ⟨q,K.det,N i (L K J s ρ),hk,ho,WedgeRank.rank_one (skew i hi) hl,?_⟩
  exact commute_det (reversal h.left hi hr h.product h.difference)

theorem reverse_regular {f : S} {j : ℕ} (h : RegularMarker (-f) j) : RegularMarker f j := by
  obtain ⟨q,d,A,hd,ho,r,e⟩ := h
  exact ⟨q,-d,A,by rw [map_neg];exact neg_ne_zero.mpr hd,ho,r,by rw [← e];ring⟩

theorem singular (hi : i^2 = -1)
    (hl : (at0.mapMatrix (L K J s ρ)).rank ≤ 1)
    (hr : (at0.mapMatrix (L J K s ρ)).rank ≤ 1) :
    SingularMarker (test i K J s ρ) :=
  ⟨_,_,WedgeRank.rank_zero (skew i hi) hl,WedgeRank.rank_zero (skew i hi) hr,rfl⟩

end SU8.PolarFactors
