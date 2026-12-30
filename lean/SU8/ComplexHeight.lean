import SU8.IsolationDisk

/-! Height bound for a real expression in complex algebraic
coordinates. Only the final expression needs to be real. -/
open Polynomial SU8.BitCost
noncomputable section
namespace SU8.ComplexHeight
set_option maxHeartbeats 900000

variable {ι B : Type} [CommRing B] [Algebra (Symbols ι) B]

def evalC (x : ι → ℤ) := Complex.ofRealHom.comp (realEval x)

theorem real_height {y : B} (hy : Scaled (Symbols ι) y) :
    ∃ fs : List (Formula ι), ∀ (x : ι → ℤ) (v : ℕ) (_ : 1 ≤ v)
      (_ : ∀ i, |x i| ≤ 2^v) (σ : B →+* ℂ), σ.comp (algebraMap (Symbols ι) B) = evalC x →
      ∀ r : ℝ, σ y = (r:ℂ) → presents (weight fs*v) (fs.map (run x)) r := by
  obtain ⟨d,hd,p,hmonic,hp⟩ := hy
  obtain ⟨fs,hf⟩ := symbolic_horner (p.comp (C d * X))
  refine ⟨fs, ?_⟩
  intro x v hv hx σ hσ r hr
  have hw := book_bound hv hx (tariff:=id) monotone_id fs
  refine ⟨hw.2.1,?_,?_⟩
  · have hn : MvPolynomial.eval x d ≠ 0 := by
      have h := (hd.map σ).ne_zero
      change σ.comp (algebraMap (Symbols ι) B) d ≠ 0 at h
      rw [hσ] at h
      intro he
      exact h (by simp [evalC,realEval,he])
    by_contra! hz
    have hu := (hf x).2 hz
    rw [map_comp,Polynomial.map_mul,map_C,map_X,comp_eq_zero_iff] at hu
    have hbad := (hu.resolve_left (hmonic.map _).ne_zero).2
    have hdeg := natDegree_C_mul_X _ hn
    rw [hbad,natDegree_C] at hdeg
    contradiction
  · rw [(hf x).1,eval₂_comp,eval₂_mul,eval₂_C,eval₂_X]
    have h := congrArg σ hp
    rw [hom_eval₂,hσ,map_mul,map_zero,hr] at h
    rw [← RingHom.comp_apply,hσ] at h
    apply Complex.ofRealHom.injective
    rw [hom_eval₂,map_mul,map_zero]
    exact h

end SU8.ComplexHeight
