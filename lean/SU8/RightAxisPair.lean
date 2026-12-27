import SU8.RightAxis
import SU8.Sectors

/-! Simultaneous two-axis representation with opposite Y rotations. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane SU8.Sectors
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightPlane

theorem axis_diagonal {U : Single} (hu : Uᴴ = U) (ht : U.trace = 0) (he : Un U) :
    ∃ L : Single, L ∈ SU B ∧ U = L * pauliZ * Lᴴ := by
  obtain ⟨η,hη⟩ := Rotation.circle_root (argument (U 0 1))
  obtain ⟨t,ht'⟩ := polar_entry hu he ht η ‖U 0 1‖ (by rw [hη,recover_argument])
  exact ⟨basis η t,su_mul (su_z _) (su_frame _),ht'⟩

theorem free_z (A : Single) (u : Circle) :
    A * rotZ u * pauliZ * (A * rotZ u)ᴴ = A * pauliZ * Aᴴ := by
  have h : rotZ u * pauliZ = pauliZ * rotZ u := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ,pauliZ,diagonal_mul,mul_diagonal]
  rw [Matrix.mul_assoc A (rotZ u) pauliZ,h,conjTranspose_mul,← Matrix.mul_assoc A pauliZ,Matrix.mul_assoc,
    ← Matrix.mul_assoc (rotZ u),(z_unit u).right,Matrix.one_mul]

theorem y_root (r : Circle) : ∃ k : Circle, y k * y k = y r := by
  obtain ⟨k,hk⟩ := Rotation.circle_root r
  refine ⟨k,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y,frame,rotY,spin,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,
      ← hk,Complex.mul_re,Complex.mul_im] <;> ring

theorem axis_pair {U V : Single}
    (hu : Uᴴ = U) (tu : U.trace = 0) (uu : Un U)
    (hv : Vᴴ = V) (tv : V.trace = 0) (uv : Un V) :
    ∃ (H : Single) (k : Circle), H ∈ SU B ∧
      U = (H * y k) * pauliZ * (H * y k)ᴴ ∧
      V = (H * (y k)ᴴ) * pauliZ * (H * (y k)ᴴ)ᴴ := by
  obtain ⟨L,hl,el⟩ := axis_diagonal hv tv uv
  obtain ⟨R,hr,er⟩ := axis_diagonal hu tu uu
  obtain ⟨q,hq⟩ := frame_of_su (su_mul (su_adj hl) hr)
  obtain ⟨u,r,v,e,_⟩ := euler_pair (frame_unit q)
  change rotZ u * y r * rotZ v = frame q at e
  rw [hq] at e
  obtain ⟨k,hk⟩ := y_root r
  refine ⟨L * rotZ u * y k,k,su_mul (su_mul hl (su_z u)) (y_su k),?_,?_⟩
  · rw [Matrix.mul_assoc _ (y k) (y k),hk,← free_z (L * rotZ u * y r) v,
      Matrix.mul_assoc L (rotZ u),Matrix.mul_assoc L,e,
      ← Matrix.mul_assoc,(un_of_su hl).right,Matrix.one_mul,er]
  · rw [Matrix.mul_assoc _ (y k),(un_of_su (y_su k)).right,Matrix.mul_one,free_z,el]

end SU8.RightPlane
