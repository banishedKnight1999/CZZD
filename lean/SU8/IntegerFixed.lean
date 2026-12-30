import SU8.IntegerSpin

/-! Constant matrices have denominators 1, 2 and 1.
The two occurrences of the middle rotation contribute four in total. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
def idleG : Piece B := ⟨1,1⟩
def middleNum := spinG 2 (packG 1 1) (packG (-1) (-1))
def fixedNum : Piece T :=
  ⟨diagonal (fun i => if i.2.1 = 0 then 1 else if i.1 = 0 then -packG 0 1 else packG 0 1),1⟩

theorem idle_spec (p : ℕ) : Spec p 0 0 idleG 1 := by
  refine ⟨by decide,by simp [idleG],?_⟩
  rw [idleG];simp only [map_one,Int.cast_one,one_smul]

theorem middle_spec (p : ℕ) : Spec p 0 1 middleNum middleG := by
  refine ⟨by decide,by simp [middleNum,spinG],?_⟩
  unfold middleNum middleG quat
  apply spinG_eq <;> apply Complex.ext <;>
    norm_num [packG,emb,GaussianInt.toComplex_def₂]

theorem fixed_spec (p : ℕ) : Spec p 0 0 fixedNum fixedC := by
  refine ⟨by decide,by simp [fixedNum],?_⟩
  have u : emb (packG 0 1) = Complex.I := by
    apply Complex.ext <;> norm_num [packG,emb,GaussianInt.toComplex_def₂]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [fixedNum,fixedC,RingHom.mapMatrix_apply,map_apply,Int.cast_one,one_smul,
      diagonal_apply_eq]
    split
    · exact map_one _
    split
    · rw [map_neg,u]
    exact u
  simp [fixedNum,fixedC,diagonal_apply_ne _ h]

end SU8.IntegerVerifier
