import SU8.SparseStart

/-! Evaluate N(L) by the four nonzero upper-triangular pairs,
then take the determinant of the symmetric commutator. -/
open Matrix SU8.PolarPolynomial SU8.Radical SU8.SpinChart SU8.Residue
open SU8.PackedMarker SU8.PackedCubic SU8.SparseWedge SU8.PackedFactors
noncomputable section
namespace SU8.SparseMarker
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1100

attribute [local irreducible] plus minus includeK relation z c PackedLane.prodCode PackedLane.sumCode
set_option maxHeartbeats 420000

theorem dense_basis (O : Signals K) (i : K) (h : dense (bands i) = generators i) :
    dense (sparse O i) = family (Radical.base (Q O)) (generators (includeK i)) := by
  rw [sparse,← dense_map,h,← generators_map includeK i,family_comp]

theorem result_eq (O : Signals K) {i : K} (h : dense (bands i) = generators i)
    (g : dense (bands (-i)) = generators (-i)) :
    result O i = fastMarker W (Q O) (generators (includeK i)) (generators (-(includeK i)))
      (A O) (B O) (L O) (J O) := by
  simp only [result,X,Y,act,contraction_eq,dense_basis O _ h,dense_basis O _ g,
    map_neg,fastMarker,fastReduced,P,T]

theorem result_pair (O : Signals K) {i : K} (h : dense (bands i) = generators i)
    (g : dense (bands (-i)) = generators (-i)) :
    (result O i).a = (fastSystem z c (includeK i) (SpinChart.change includeK O)).p₀ ∧
    (result O i).b = (fastSystem z c (includeK i) (SpinChart.change includeK O)).p₁ := by
  rw [result_eq O h g]
  simp only [fastSystem,fastTerms,L,J,Q,sigma,D₀,D₁,A,B,frame,W,and_self]

theorem plus_result : (result plus 469).a = positive.p₀ ∧ (result plus 469).b = positive.p₁ := by
  have t := result_pair plus basis_plus basis_minus
  rw [map_ofNat] at t
  exact t

theorem minus_result : (result minus (-469)).a = negative.p₀ ∧
    (result minus (-469)).b = negative.p₁ := by
  have h : dense (bands (-(-469))) = generators (-(-469):K) := by
    rw [neg_neg];exact basis_plus
  have t := result_pair minus basis_minus h
  rw [map_neg,map_ofNat] at t
  exact t

end SU8.SparseMarker
