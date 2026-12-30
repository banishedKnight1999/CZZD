import SU8.PackedRecovery

/-! Lift the evaluation of the polar columns to the three-column
projection in the packed ring. All leading powers are explicit. -/
open Polynomial SU8.Residue SU8.PackedCubic SU8.PackedLane SU8.PackedFactors
open SU8.ProxySymbols SU8.ProxyResidue SU8.GaussianPoly SU8.CoreEquations
open SU8.AnchorEquations SU8.CubicRing SU8.PolarPolynomial SU8.MarkerChecks
open SU8.PackedRecovery SU8.Elimination SU8.Weight
noncomputable section
namespace SU8.ProjectionValues
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
set_option exponentiation.threshold 1100

attribute [local irreducible] plus minus includeK relation PackedLane.prodCode PackedLane.sumCode
attribute [local irreducible] symbolic vars b₃ b₂ b₁ b₀

def resultant (m : ℕ) (p : Two A) := (syl 3 m symbolic.b.coeff p.coeff).det

variable {d : K}

theorem avg_of_sum {r x y : R} (h : r+r=x+y) : r = avg x y := by
  unfold avg
  rw [← h,← two_mul,← mul_assoc,half_cubic,one_mul]

theorem average (u v w : Terms R) (h : merge u u = merge v w) :
    u.q = avg v.q w.q ∧ u.d = avg v.d w.d ∧
    u.p₀ = avg v.p₀ w.p₀ ∧ u.p₁ = avg v.p₁ w.p₁ :=
  ⟨avg_of_sum (congrArg Terms.q h), avg_of_sum (congrArg Terms.d h),
    avg_of_sum (congrArg Terms.p₀ h), avg_of_sum (congrArg Terms.p₁ h)⟩

theorem components (hd : d ≠ 0) :
    let f := symbolic.map (read d)
    f.q = PackedFactors.q ∧ f.d = PackedFactors.d ∧
    f.p₀ = avg left.p₀ right.p₀ ∧ f.p₁ = avg left.p₁ right.p₁ := by
  exact average (symbolic.map (read d)) left right (combined includeK hd PackedCubic.z PackedCubic.c)

theorem length (hd : d ≠ 0) : read d inputLength = x₂ := by
  apply avg_of_sum
  rw [← two_mul]
  exact combined_length includeK hd PackedCubic.z PackedCubic.c

theorem coeff_base (φ : A[X] →+* D) (p : Two A) :
    φ ∘ p.coeff = (p.map φ).coeff := by
  funext i
  rw [coeff_map];rfl

theorem evaluate (hd : d ≠ 0) {m : ℕ} (he : Even m)
    {p : Two A} (hp : p.natDegree ≤ m) {v : R} (e : read d p = v) :
    save ((resultant m p).map (atResidue d)) = b₃^m * fastNorm v := by
  change cut d (resultant m p) = _
  have degree : (p.map (cut d)).natDegree ≤ m := natDegree_map_le.trans hp
  have norm := polynomial_norm (law hd) he degree
  rw [read_eq] at e
  rw [e,(recover hd).2.2.2] at norm
  rw [resultant,FixedProxy.map_syl,coeff_base (cut d) p,fastNorm_eq]
  exact norm

theorem bound : Bounds (axes A) symbolic := by
  rw [symbolic]
  exact real_bound _

theorem q_eq (hd : d ≠ 0) :
    save ((resultant 4 symbolic.q).map (atResidue d)) = word ResidueData.Q (by decide) :=
  (evaluate hd (by decide) (input_degree bound.q) (components hd).1).trans checkQ

theorem d_eq (hd : d ≠ 0) :
    save ((resultant 4 symbolic.d).map (atResidue d)) = word ResidueData.E (by decide) :=
  (evaluate hd (by decide) (input_degree bound.d) (components hd).2.1).trans checkE

theorem x_eq (hd : d ≠ 0) :
    save ((resultant 2 inputLength).map (atResidue d)) = word ResidueData.X2 (by decide) :=
  (evaluate hd (by decide) (input_degree (length_bound _)) (length hd)).trans checkX

end SU8.ProjectionValues
