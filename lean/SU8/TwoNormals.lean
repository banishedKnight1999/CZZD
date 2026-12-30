import SU8.ThirdPlane

/-! The prescribed meridian and the determinant equation each
impose one real linear constraint on a unit vector. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.QuaternionLift SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
theorem triple (x y z : V 3) :
    cross x (cross y z) = (x ⬝ᵥ z) • y - (x ⬝ᵥ y) • z := by
  funext i
  fin_cases i <;> simp [cross,dotProduct,Fin.sum_univ_three] <;> ring

theorem dep (h : cross x y = 0) (a : x ≠ 0) :
    y = ((x ⬝ᵥ y) / (x ⬝ᵥ x)) • x := by
  have b := triple x x y
  rw [h,show cross x 0 = 0 by funext i;fin_cases i <;> simp [cross]] at b
  have e := (sub_eq_zero.mp b.symm).symm
  have p : 0 < x ⬝ᵥ x := (len_sq _).symm ▸ sq_pos_of_pos (len_pos a)
  conv_lhs => rw [← inv_smul_smul₀ p.ne' y,e,smul_smul,← div_eq_inv_mul]

def both (x y t : V 3) := x ⬝ᵥ t = 0 ∧ y ⬝ᵥ t = 0

theorem both_space (x y : V 3) : Space (both x y) where
  zero := ⟨dotProduct_zero _,dotProduct_zero _⟩
  add := fun _ _ a b => ⟨(normal_space _).add a.1 b.1,(normal_space _).add a.2 b.2⟩
  scale := fun r _ a => ⟨(normal_space _).scale r a.1,(normal_space _).scale r a.2⟩

theorem both_active (x y : V 3) : Active (both x y) := by
  by_cases h : cross x y = 0
  · by_cases a : x = 0
    · obtain ⟨w,b,c⟩ := normal_active y
      exact ⟨w,⟨by rw [a,zero_dotProduct],b⟩,c⟩
    obtain ⟨w,b,c⟩ := normal_active x
    refine ⟨w,⟨b,?_⟩,c⟩
    rw [dep h a,smul_dotProduct,show x ⬝ᵥ w=0 from b,smul_zero]
  exact ⟨_,QuaternionLift.perpendicular x y,h⟩

def normal (x y : V 3) := RealBasis.select _ (both_space x y) (both_active x y)

theorem normal_ok (x y : V 3) :
    both x y (normal x y) ∧ normal x y ⬝ᵥ normal x y = 1 :=
  ⟨(selected (both_space x y) (both_active x y)).1,
    (selected (both_space x y) (both_active x y)).2.1⟩

theorem normal_cost {ax by₀ : Samples → V 3} (f : Ok live ax) (g : Ok live by₀) :
    Ok live (fun d => normal (ax d) (by₀ d)) := by
  apply select_cost (p:=fun d => both (ax d) (by₀ d)) (h:=fun d => both_space (ax d) (by₀ d)) (g:=fun d => both_active (ax d) (by₀ d))
  intro D G e t h r
  exact ((dot_cost (f.pull h) r).eq (Reg.zero G)).and ((dot_cost (g.pull h) r).eq (Reg.zero G))

end SU8.OutputBoundary
