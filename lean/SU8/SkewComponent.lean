import SU8.OutputPair

/-! Move the skew part of the first local factor to a single
Y rotation. The scalar cosine has the prescribed nonnegative sign. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputSplit
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U H : Single} {z : Circle}
def gy (U : Single) := (U 0 1).re
def rad (U : Single) := 1 - gy U ^ 2
def c (U : Single) := Real.sqrt (rad U)
def delta (U : Single) := argument ((c U:ℂ)+(gy U:ℂ)*Complex.I)
def trim (U : Single) :=
  if c U=0 then (1:Single) else
  quat ((U 0 0).re/c U) ((U 0 1).im/c U) 0 ((U 0 0).im/c U)

theorem rad_eq (h : U ∈ SU B) :
    rad U = (U 0 0).re^2 + (U 0 1).im^2 + (U 0 0).im^2 := by
  have t := (RegularShift.components_ok h).1
  simp [RegularShift.components,Junction.dot,Fin.sum_univ_four] at t
  unfold rad gy
  linarith

theorem c_sq (h : U ∈ SU B) : c U^2 = rad U := by
  apply Real.sq_sqrt
  rw [rad_eq h]
  positivity

theorem delta_ok (h : U ∈ SU B) : (delta U).val = (c U:ℂ)+(gy U:ℂ)*Complex.I := by
  have t := recover_argument ((c U:ℂ)+(gy U:ℂ)*Complex.I)
  have a : c U^2+gy U^2=1 := by rw [c_sq h,rad];ring
  rwa [realCircle _ _ a,Complex.ofReal_one,mul_one] at t

theorem trim_unit (h : U ∈ SU B) : trim U ∈ SU B := by
  unfold trim
  split
  · exact (SU B).one_mem
  next a =>
    apply quat_su
    field_simp
    nlinarith [c_sq h,rad_eq h]

theorem trim_symmetric (U : Single) : (trim U)ᵀ=trim U := by
  unfold trim
  split
  · exact transpose_one
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat,spin,Complex.star_def]

theorem trim_eq (h : U ∈ SU B) (i j : B) :
    U i j = ((c U:ℂ) • trim U + ((gy U:ℂ)*Complex.I) • pauliY) i j := by
  have e : U = quat (U 0 0).re (U 0 1).im (gy U) (U 0 0).im :=
    (RegularShift.components_ok h).2
  conv_lhs => rw [e]
  unfold trim
  split
  next a =>
    have t : (U 0 0).re^2 + (U 0 1).im^2 + (U 0 0).im^2=0 := by rw [← rad_eq h,← c_sq h,a];norm_num
    have p : (U 0 0).re = 0 := by nlinarith [sq_nonneg (U 0 1).im,sq_nonneg (U 0 0).im]
    have q : (U 0 1).im = 0 := by nlinarith [sq_nonneg (U 0 0).im]
    have r : (U 0 0).im = 0 := by nlinarith
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [a,p,q,r,quat,spin,pauliY,Complex.star_def]
  next a =>
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [quat,spin,pauliY,Complex.star_def,← Complex.ofReal_div] <;> field_simp

end SU8.OutputSplit
