import SU8.MagicCosts
import SU8.CartanTriple

/-! Select a unit vector from a real subspace by the first
nonzero orthogonal projection of a standard basis vector. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.RealBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

abbrev V (n : ℕ) := Fin n → ℝ
variable {n : ℕ} {x y z : V n} {P : V n → Prop}
structure Space (P : V n → Prop) : Prop where
  zero : P 0
  add : ∀ ⦃x y⦄, P x → P y → P (x+y)
  scale : ∀ (a : ℝ) ⦃x⦄, P x → P (a • x)

def Active (P : V n → Prop) := ∃ x, P x ∧ x ≠ 0

def Preferred (P : V n → Prop) (x : V n) :=
  P x ∧ x ⬝ᵥ x = 1 ∧ ∃ i, 0 < x i ∧ (∀ j, j < i → ∀ y, P y → y j = 0) ∧
    ∀ y, P y → x i * (x ⬝ᵥ y) = y i

def eSpace (h : Space P) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | P (fun i => x i)}
  zero_mem' := h.zero
  add_mem' := fun a b => h.add a b
  smul_mem' := fun a _ b => h.scale a b

theorem Space.project (h : Space P) (i : Fin n) :
    ∃ w, P w ∧ ∀ y, P y → w ⬝ᵥ y = y i := by
  let K := eSpace h
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let w := K.orthogonalProjection e
  refine ⟨(fun j => w.val j),w.property,?_⟩
  intro y b
  let t : K := ⟨(WithLp.equiv 2 (V n)).symm y,b⟩
  have g : inner t.val w.val = inner t.val e :=
    K.inner_orthogonalProjection_eq_of_mem_left t e
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_single_right] at g
  simpa only [star_trivial,one_mul,starRingEnd_apply] using g

theorem Space.first (h : Space P) (g : Active P) : ∃ x, Preferred P x := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => ∃ y, P y ∧ y i ≠ 0)
  have a : s.Nonempty := by
    obtain ⟨v,hv,e⟩ := g
    obtain ⟨j,b⟩ := Function.ne_iff.mp e
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,hv,b⟩⟩
  let i := s.min' a
  obtain ⟨v,b,c⟩ := (Finset.mem_filter.mp (s.min'_mem a)).2
  obtain ⟨w,u,t⟩ := h.project i
  have e : w ≠ 0 := by
    intro f
    apply c
    rw [← t v b,f,zero_dotProduct]
  have k : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg
    fun j _ => mul_self_nonneg (w j)) (fun f => e (dotProduct_self_eq_zero.mp f.symm))
  let q := Real.sqrt (w ⬝ᵥ w)
  have m : 0 < q := Real.sqrt_pos.2 k
  have r : w ⬝ᵥ w = q*q := (Real.mul_self_sqrt k.le).symm
  have z : (q⁻¹ • w) i = q := by
    rw [Pi.smul_apply,smul_eq_mul,← t w u,r,← mul_assoc,inv_mul_cancel₀ m.ne',one_mul]
  refine ⟨q⁻¹ • w,h.scale _ u,?_,i,by rw [z];exact m,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,r]
    field_simp
  · intro j hj y hy
    by_contra v
    exact (not_le_of_gt hj) (s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,v⟩))
  intro y hy
  rw [z,smul_dotProduct,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ m.ne',one_mul,t _ hy]

end SU8.RealBasis
