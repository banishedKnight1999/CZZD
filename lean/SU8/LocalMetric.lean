import SU8.BellMetric
import SU8.ClampCosts

/-! Frobenius change from the local quaternion. The two
unchanged single-qubit factors preserve the required distance. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
open SU8.Encoding
theorem quaternion_sub (v w : Col) : quatW (v-w) = quatW v - quatW w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatW,quat,spin] <;> ring

theorem quaternion_norm (v : Col) :
    Encoding.F (quatW v) = Encoding.root B * norm4 v := by
  rw [Encoding.F,Encoding.root,norm4,← Real.sqrt_mul (by positivity)]
  apply congrArg Real.sqrt
  simp [Word.B,Fin.sum_univ_two,Fin.sum_univ_four,quatW,quat,spin,Complex.star_def,
    Complex.sq_norm,Complex.normSq_apply,dot]
  ring

theorem root_two : Encoding.root B * Encoding.root B = 2 := by
  rw [← sq,root_sq];norm_num [Word.B]

theorem local_diff {A L : Single} (a : A ∈ SU B) (b : L ∈ SU B) (v w : Col) :
    Encoding.F ((Aᴴ*quatW v) ⊗ₖ L - (Aᴴ*quatW w) ⊗ₖ L) = 2*norm4 (v-w) := by
  have e (X Y : Single) : X ⊗ₖ L - Y ⊗ₖ L = (X-Y) ⊗ₖ L := by
    ext i j; simp [kroneckerMap_apply,sub_mul]
  rw [e,F_tensor,← Matrix.mul_sub,← quaternion_sub,F_left (Sectors.un_of_su a).adj,
    quaternion_norm,F_unit (Sectors.un_of_su b),mul_right_comm,root_two]

theorem product_error {X X' Y Y' Z : Pair} (u : Un X) (v : Un Y') (w : Un Z) :
    Encoding.F (X'*Y'*Z-X*Y*Z) ≤ Encoding.F (X'-X) + Encoding.F (Y'-Y) := by
  rw [← Matrix.sub_mul,F_right w]
  apply (F_tri _ (X*Y') _).trans
  rw [← Matrix.sub_mul,← Matrix.mul_sub,F_right v,F_left u]

end SU8.RegularShift
