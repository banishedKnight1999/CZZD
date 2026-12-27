import SU8.Univariate
import SU8.SelectionBound
/-! A canonical finite selection rule on the real roots of the degree 648
polynomial. This is an exact mathematical specification over the reals. -/
open SU8.Marker SU8.Fiber SU8.Global SU8.Rotation SU8.Selection SU8.AxisTheorem
open SU8.Finite SU8.Elimination SU8.Physical SU8.Recover SU8.Univariate
open SU8.Exclusion SU8.SelectionBound
noncomputable section
namespace SU8.Algorithm
open Polynomial

def lift (z : ℝ) := (z + Real.sqrt (z^2+4))/2

theorem lift_positive (z : ℝ) : 0 < lift z := by
  have hs := Real.sq_sqrt (show 0 ≤ z^2+4 by positivity)
  have ht := Real.sqrt_nonneg (z^2+4)
  unfold lift
  nlinarith

theorem lift_right (z : ℝ) : lift z - (lift z)⁻¹ = z := by
  have h := (lift_positive z).ne'
  have hs := Real.sq_sqrt (show 0 ≤ z^2+4 by positivity)
  field_simp
  unfold lift
  nlinarith

theorem lift_left {t : ℝ} (ht : 0 < t) : lift (t-t⁻¹) = t := by
  apply SU8.Projection.slope_mono.injOn (lift_positive _) ht
  simpa only [SU8.Projection.slope,one_div] using lift_right (t-t⁻¹)

variable {U : M8} {E : Triple}
def psi (D : Forms U E) := fold 648 (projection D)
def rootsOf (D : Forms U E) := (psi D).roots.toFinset

theorem root_count (D : Forms U E) : (rootsOf D).card ≤ 648 :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fold_degree _ _))

theorem root_iff (hu : Un U) (hd : transversal U) (D : Forms U E)
    (hn : (projection D).eval 0 ≠ 0) (z : ℝ) :
    z ∈ rootsOf D ↔ lift z ∈ positiveRoots (projection D) := by
  have hp : projection D ≠ 0 := fun h => hn (by rw [h,eval_zero])
  have hq : psi D ≠ 0 := by
    intro h
    have he : (psi D).natDegree = 648 := exact_degree hu hd D hn
    rw [h,natDegree_zero] at he
    exact (by decide : (0:ℕ) ≠ 648) he
  have ht := lift_positive z
  have hs := Univariate.identity hu hd D ht.ne'
  rw [lift_right] at hs
  rw [rootsOf,Multiset.mem_toFinset,mem_roots hq,IsRoot,positiveRoots,
    Finset.mem_filter,Multiset.mem_toFinset,mem_roots hp,IsRoot,hs,mul_eq_zero,
    or_iff_right (pow_ne_zero 648 ht.ne'),and_iff_left ht]
  rfl

open Classical in
def acceptedInputs (D : Forms U E) (z : ℝ) :=
  (inputs D (lift z)).filter fun v => Pass E (SU8.Finite.cross U (lift z) v)

def goodRoots (D : Forms U E) :=
  (rootsOf D).filter fun z => (acceptedInputs D z).Nonempty

theorem nonempty (hu : Un U) (D : Forms U E) (hd : transversal U)
    (hk : deltaK (Quartic.coefficients U) ≠ 0)
    (hb : vertical D ≠ 0) (hp : (projection D).eval 0 ≠ 0) : (goodRoots D).Nonempty := by
  classical
  obtain ⟨t,ht,z,hz,ha⟩ := (four_tests hu D hd hk hb hp).2.2.1
  have he := lift_left (Finset.mem_filter.mp ht).2
  refine ⟨t-t⁻¹,Finset.mem_filter.mpr ⟨(root_iff hu hd D hp _).mpr (by rwa [he]),?_⟩⟩
  refine ⟨z,Finset.mem_filter.mpr ?_⟩
  rw [he]
  exact ⟨hz,ha⟩


def pick (s : Finset (Option ℝ)) (h : s.Nonempty) : Option ℝ :=
  (show Finset (WithTop ℝ) from s).min' h

theorem pick_mem (s : Finset (Option ℝ)) (h : s.Nonempty) : pick s h ∈ s :=
  Finset.min'_mem (show Finset (WithTop ℝ) from s) h

def choosePair (D : Forms U E) (h : (goodRoots D).Nonempty) : ℝ × Option ℝ :=
  let z := (goodRoots D).min' h
  have h' : (acceptedInputs D z).Nonempty :=
    (Finset.mem_filter.mp (Finset.min'_mem (goodRoots D) h)).2
  (z, pick (acceptedInputs D z) h')

theorem choose_spec (D : Forms U E) (h : (goodRoots D).Nonempty) :
    (choosePair D h).1 ∈ rootsOf D ∧
    (choosePair D h).2 ∈ inputs D (lift (choosePair D h).1) ∧
    Pass E (SU8.Finite.cross U (lift (choosePair D h).1) (choosePair D h).2) := by
  classical
  have he := Finset.mem_filter.mp (Finset.min'_mem (goodRoots D) h)
  have hp := pick_mem _ he.2
  unfold acceptedInputs at hp
  exact ⟨he.1,Finset.mem_filter.mp hp⟩

/-- Every nonzero test below is computed from the target. The selected pair
uses minimum in the orders on real numbers and on real numbers with infinity last. -/
theorem deterministic (hu : Un U) (hd : transversal U)
    (hk : deltaK (Quartic.coefficients U) ≠ 0)
    (hb : vertical (forms U) ≠ 0) (hp : (projection (forms U)).eval 0 ≠ 0) :
    let D := forms U
    let r := choosePair D (nonempty hu D hd hk hb hp)
    (psi D).natDegree = 648 ∧ (rootsOf D).card ≤ 648 ∧
    (∀ t, (inputs D t).card ≤ 3) ∧
    r.1 ∈ rootsOf D ∧ r.2 ∈ inputs D (lift r.1) ∧
    Pass generators (SU8.Finite.cross U (lift r.1) r.2) ∧
    solution U generators (lift r.1) r.2 := by
  let D := forms U
  obtain ⟨hr,hv,ha⟩ := choose_spec D (nonempty hu D hd hk hb hp)
  exact ⟨exact_degree hu hd D hp,root_count D,input_count D hb,
    hr,hv,ha,accepted hu hd D hb hv ha⟩

end SU8.Algorithm
