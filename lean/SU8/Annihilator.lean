import SU8.FastRing

/-! An integral dependence relation yields integer coefficients
with a fixed degree bound. Specialization commutes with evaluation,
including simultaneous specialization at several conjugate roots. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

theorem Poly.specialize (S : Stage) (f : (Integers S)[X]) :
    Poly S (fun i x => f.map (evaluate S i x)) :=
  ⟨⟨f.natDegree,fun _ _ => natDegree_map_le⟩,
    fun j => (coeff_eval S (f.coeff j)).congr fun _ _ => (coeff_map _ _).symm⟩

def Compatible {B : Type} [CommRing B] [Algebra (Integers S) B]
    (i : S.Shape) (x : S.In i) (σ : B →+* ℝ) :=
  σ.comp (algebraMap (Integers S) B) = (Int.castRingHom ℝ).comp (evaluate S i x)

theorem simultaneous {B : Type} [CommRing B] [Algebra (Integers S) B]
    {y : B} (h : Scaled (Integers S) y)
    (e : ∀ i x, ∃ σ : B →+* ℝ, Compatible (S:=S) i x σ) :
    ∃ p, Poly S p ∧ (∀ i x, p i x ≠ 0) ∧
      ∀ i x (σ : B →+* ℝ), Compatible (S:=S) i x σ → value (p i x) (σ y) = 0 := by
  obtain ⟨d,hd,f,hf,u⟩ := h
  refine ⟨_,Poly.specialize S (f.comp (C d*X)),?_,?_⟩
  · intro i x
    obtain ⟨σ,b⟩ := e i x
    have w : evaluate S i x d ≠ 0 := by
      have t := (hd.map σ).ne_zero
      change σ.comp (algebraMap (Integers S) B) d ≠ 0 at t
      rw [b] at t
      exact_mod_cast (show (evaluate S i x d:ℝ) ≠ 0 from t)
    rw [map_comp,Polynomial.map_mul,map_C,map_X]
    intro z
    have v := ((comp_eq_zero_iff.mp z).resolve_left (hf.map _).ne_zero).2
    have a := natDegree_C_mul_X _ w
    rw [v,natDegree_C] at a
    contradiction
  · intro i x σ b
    unfold value
    rw [eval₂_map,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X]
    have t := congrArg σ u
    rw [hom_eval₂,b,map_mul,map_zero] at t
    rw [← RingHom.comp_apply,b] at t
    exact t

theorem Dependency.polynomial (h : Dependency S r) :
    ∃ p, Poly S p ∧ (∀ i x, p i x ≠ 0) ∧ ∀ i x, value (p i x) (r i x) = 0 := by
  obtain ⟨p,u,q,e⟩ := simultaneous (B:=Values S) (S:=S) (y:=r) h
    (fun i x => ⟨project S i x,rfl⟩)
  exact ⟨p,u,q,fun i x => e i x (project S i x) rfl⟩

theorem Z.height (h : Z S z) :
    ∃ C, ∀ i x, |z i x| ≤ (2:ℤ)^(C*S.bits i) := by
  obtain ⟨C,_,w⟩ := h.natAbs.width
  refine ⟨C,fun i x => ?_⟩
  have v : (z i x).natAbs ≤ 2^(C*S.bits i) := (w i x).le
  simpa using (show ((z i x).natAbs:ℤ) ≤ 2^(C*S.bits i) by exact_mod_cast v)

theorem Poly.small (h : Poly S p) : ∃ C, ∀ i x, RootFamily.small (p i x) (C*S.bits i) := by
  obtain ⟨d,v⟩ := h.degree
  choose c e using fun j => (h.coeff j).height
  refine ⟨∑ j ∈ Finset.range (d+1), c j,fun i x j => ?_⟩
  by_cases hj : j ≤ d
  · have b := Finset.single_le_sum (f:=c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (e j i x).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ b))
  · rw [coeff_eq_zero_of_natDegree_lt ((v i x).trans_lt (lt_of_not_ge hj)),abs_zero]
    positivity

theorem Dependency.height (h : Dependency S r) :
    ∃ C, ∀ i x, ∃ l, presents (C*S.bits i) l (r i x) := by
  obtain ⟨p,g,n,e⟩ := h.polynomial
  obtain ⟨C,c⟩ := g.small
  refine ⟨C,fun i x => ⟨_,Newton.represents (c i x) (n i x) (Nat.lt_succ_self _) ?_⟩⟩
  rw [Newton.liftZ,eval_map]
  exact e i x

end SU8.Circuit
