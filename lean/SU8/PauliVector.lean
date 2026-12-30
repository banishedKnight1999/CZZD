import SU8.ComputedAlignment
import SU8.RightTilt
import SU8.RightAxis

/-! Read the real vector of a traceless Hermitian two by two
matrix and recover the normalized direction with the prescribed sign. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PauliVector
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.FrameChoice SU8.RealBasis SU8.RightPlane SU8.RightTilt
open scoped Classical
def vec (H : Single) : V 3 := ![(H 0 1).re,-(H 0 1).im,(H 0 0).re]
def spinVec (U : Single) : V 3 := ![(U 0 1).im,(U 0 1).re,(U 0 0).im]
def mat (x : V 3) := sigma (x 0) (x 1) (x 2)
def len (x : V 3) := Real.sqrt (x ⬝ᵥ x)
def normalized (x : V 3) := (len x)⁻¹ • x

variable {x y : V 3} {H U : Single}

theorem vec_eq (h : Vec H) : mat (vec H) = H := by
  have ht := h.2
  rw [tr2] at ht
  have a := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ht)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [mat,sigma,vec,herm10 h.1,diag_re h.1,a]

theorem vec_spin (h : U ∈ SU B) : U = turn (U 0 0).re 1 (mat (spinVec U)) := by
  have e := RegularShift.components_ok h
  exact e.2.trans (quat_turn _ _ _ _)

theorem trace_mul (x y : V 3) : trace (mat x * mat y) = 2 * ((x ⬝ᵥ y:ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [mat,sigma,trace,Matrix.mul_apply,Fin.sum_univ_two,dotProduct,Fin.sum_univ_three] <;> ring

theorem unit_mat (h : x ⬝ᵥ x = 1) : Axis (mat x) :=
  sigma_axis (by simpa [dotProduct,Fin.sum_univ_three,sq] using h)

theorem axis_un (h : Axis H) : Un H := by
  obtain ⟨V,hv,rfl⟩ := axis_basis h
  have z : Un pauliZ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,pauliZ,Matrix.one_apply]
  exact ((uu hv).mul z).mul (uu hv).adj

theorem nonnegative (x : V 3) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem len_sq (x : V 3) : len x ^ 2 = x ⬝ᵥ x := Real.sq_sqrt (nonnegative x)

theorem len_pos (a : x ≠ 0) : 0 < len x := by
  apply Real.sqrt_pos.mpr
  obtain ⟨i,hi⟩ := Function.ne_iff.mp a
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

theorem normalized_unit (a : x ≠ 0) : normalized x ⬝ᵥ normalized x = 1 := by
  simp only [normalized,smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,← sq,
    inv_pow,← len_sq,inv_mul_cancel₀ (pow_ne_zero 2 (len_pos a).ne')]

theorem factor (x : V 3) : mat x = (len x:ℂ) • mat (normalized x) := by
  by_cases t : x = 0
  · subst x
    ext i j;fin_cases i <;> fin_cases j <;> simp [mat,sigma,normalized]
  rw [mat,mat,← hom]
  simp only [normalized,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (len_pos t).ne']

end SU8.PauliVector
