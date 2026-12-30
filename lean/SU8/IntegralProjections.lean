import SU8.ProjectionMarker
import SU8.ProjectionDerivative

/-! The degree bounds lift the checked congruences modulo z^655
to identities of full polynomials in the residue field. -/
open Polynomial SU8.Residue SU8.Residue.Code SU8.PackedLane SU8.ProxySymbols
open SU8.ProxyResidue SU8.CoreEquations SU8.AnchorEquations SU8.Weight
open SU8.ProjectionValues SU8.PackedRecovery SU8.ResultantDegree
noncomputable section
namespace SU8.IntegralProjections
set_option maxHeartbeats 880000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100
attribute [local irreducible] symbolic vars PackedLane.prodCode PackedLane.sumCode

variable {d : K}

theorem lift {p : A[X]} {l : List ℕ} {n : ℕ} (hd : n < PackedLane.size)
    (hl : l.length ≤ PackedLane.size) (hp : p.natDegree ≤ n) (hq : (L l).value.natDegree = n)
    (he : save (p.map (atResidue d)) = word l hl) :
    p.map (atResidue d) = (L l).value :=
  unique ((natDegree_map_le.trans hp).trans_lt hd) (hq.symm ▸ hd) (he.trans (save_L l hl).symm)

theorem cubic_weight : weighted 3 3 1 symbolic.b.coeff := offset bound.b

def main : A[X] := ProjectionValues.resultant 72 (squared (raw vars))

theorem main_degree : main.natDegree ≤ 630 :=
  ResultantDegree.cubic cubic_weight (offset (m:=72) (k:=66) (square_bound _))

theorem main_map (hd : d ≠ 0) :
    main.map (atResidue d) = (L ResidueData.Pi0).value :=
  lift (by decide) (by decide) main_degree ResidueData.Pi0_profile.1 (p_eq hd)

def product : A[X] := ProjectionValues.resultant 4 symbolic.q

theorem product_degree : product.natDegree ≤ 36 :=
  ResultantDegree.cubic cubic_weight (offset (m:=4) (k:=4) bound.q)

theorem product_map (hd : d ≠ 0) :
    product.map (atResidue d) = (L ResidueData.Q).value :=
  lift (by decide) (by decide) product_degree ResidueData.Q_profile.1 (q_eq hd)

def difference : A[X] := ProjectionValues.resultant 4 symbolic.d

theorem difference_degree : difference.natDegree ≤ 36 :=
  ResultantDegree.cubic cubic_weight (offset (m:=4) (k:=4) bound.d)

theorem difference_map (hd : d ≠ 0) :
    difference.map (atResidue d) = (L ResidueData.E).value :=
  lift (by decide) (by decide) difference_degree ResidueData.E_profile.1 (d_eq hd)

def length : A[X] := ProjectionValues.resultant 2 inputLength

theorem length_degree : length.natDegree ≤ 12 :=
  ResultantDegree.cubic cubic_weight (offset (m:=2) (k:=0) (length_bound _))

theorem length_map (hd : d ≠ 0) :
    length.map (atResidue d) = (L ResidueData.X2).value :=
  lift (by decide) (by decide) length_degree ResidueData.X2_profile.1 (x_eq hd)

def discriminant : A[X] := ProjectionValues.resultant 2 (derivative symbolic.b)

theorem discriminant_degree : discriminant.natDegree ≤ 24 :=
  ResultantDegree.cubic cubic_weight der_weight

theorem discriminant_map (hd : d ≠ 0) :
    discriminant.map (atResidue d) = (L ResidueData.Disc).value :=
  lift (by decide) (by decide) discriminant_degree ResidueData.Disc_profile.1 (disc_eq hd)

def constant : A[X] := ProjectionValues.resultant 36 symbolic.p₀

theorem constant_degree : constant.natDegree ≤ 315 :=
  ResultantDegree.cubic cubic_weight (offset (m:=36) (k:=33) bound.p₀)

theorem constant_map (hd : d ≠ 0) :
    constant.map (atResidue d) = (L ResidueData.T0).value :=
  lift (by decide) (by decide) constant_degree ResidueData.T0_profile.1 (constant_eq hd)

def linear : A[X] := ProjectionValues.resultant 34 symbolic.p₁

theorem linear_degree : linear.natDegree ≤ 297 :=
  ResultantDegree.cubic cubic_weight (offset (m:=34) (k:=31) bound.p₁)

theorem linear_map (hd : d ≠ 0) :
    linear.map (atResidue d) = (L ResidueData.T1).value :=
  lift (by decide) (by decide) linear_degree ResidueData.T1_profile.1 (linear_eq hd)

def zero : A[X] := symbolic.b.coeff 0

theorem zero_degree : zero.natDegree ≤ 3 :=
  cubic_weight 0 (by decide)

theorem zero_map (hd : d ≠ 0) :
    zero.map (atResidue d) = (L ResidueData.B0).value :=
  lift (by decide) (by decide) zero_degree ResidueData.B0_profile.1 ((recover hd).1)

def leading : A[X] := symbolic.b.coeff 3

theorem leading_degree : leading.natDegree ≤ 6 :=
  cubic_weight 3 (by decide)

theorem leading_map (hd : d ≠ 0) :
    leading.map (atResidue d) = (L ResidueData.Lam).value :=
  lift (by decide) (by decide) leading_degree ResidueData.Lam_profile.1 ((recover hd).2.2.2)

end SU8.IntegralProjections
