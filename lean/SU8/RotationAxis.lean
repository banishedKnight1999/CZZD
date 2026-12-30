import SU8.RotationVectors

/-! Choose the prescribed unit fixed axis and a unit tangent
in its orthogonal plane. At the identity every vector is fixed. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.QuaternionLift
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.RealBasis SU8.Cartan SU8.MarkCartan SU8.Word SU8.Reconstruct
open scoped Kronecker
variable {x y z n u : V 3} {r : Rv} {L : R3}
def FixedSpace (L : R3) (x : V 3) := L *ᵥ x = x
def NormalSpace (x y : V 3) := x ⬝ᵥ y = 0

theorem fixed_space (L : R3) : Space (FixedSpace L) where
  zero := by rw [FixedSpace,mulVec_zero]
  add := by
    intro x y a b
    rw [FixedSpace,mulVec_add,show L *ᵥ x=x from a,show L *ᵥ y=y from b]
  scale := by
    intro a x b
    rw [FixedSpace,mulVec_smul,show L *ᵥ x=x from b]

theorem fixed_active (h : unitVec r) : Active (FixedSpace (rot r)) := by
  by_cases e : tail r = 0
  · exact ⟨![1,0,0],scalar_rotation h e _,fun b => one_ne_zero (congrFun b 0)⟩
  exact ⟨_,fixed_tail h,e⟩

theorem normal_space (x : V 3) : Space (NormalSpace x) where
  zero := dotProduct_zero _
  add := by
    intro y z a b
    rw [NormalSpace,dotProduct_add,show x ⬝ᵥ y=0 from a,show x ⬝ᵥ z=0 from b,add_zero]
  scale := by
    intro a y b
    rw [NormalSpace,dotProduct_smul,show x ⬝ᵥ y=0 from b,smul_zero]

theorem normal_active (x : V 3) : Active (NormalSpace x) := by
  by_cases e : x 0 = 0
  · exact ⟨![1,0,0],by simp [NormalSpace,dotProduct,Fin.sum_univ_three,e],
      fun b => one_ne_zero (congrFun b 0)⟩
  exact ⟨![-x 1,x 0,0],by simp [NormalSpace,dotProduct,Fin.sum_univ_three,mul_comm],
    fun b => e (congrFun b 1)⟩

def axis (L : R3) (h : Active (FixedSpace L)) := RealBasis.select _ (fixed_space L) h
def tangent (x : V 3) := RealBasis.select _ (normal_space x) (normal_active x)

theorem axis_properties (h : Active (FixedSpace L)) :
    L *ᵥ axis L h = axis L h ∧ axis L h ⬝ᵥ axis L h = 1 :=
  ⟨(selected (fixed_space L) h).1,(selected (fixed_space L) h).2.1⟩

theorem tangent_properties (x : V 3) :
    x ⬝ᵥ tangent x = 0 ∧ tangent x ⬝ᵥ tangent x = 1 :=
  ⟨(selected (normal_space x) (normal_active x)).1,
    (selected (normal_space x) (normal_active x)).2.1⟩

end SU8.QuaternionLift
