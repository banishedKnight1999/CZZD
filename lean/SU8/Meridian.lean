import SU8.FrameCosts

/-! Use the nonnegative polar sine on a free meridian and
fix its phase to one at a pole. A prescribed meridian retains its sign. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FrameChoice
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open scoped Classical

def longitude (z : ℂ) : Circle := if z = 0 then oneC else sqrtPhase (argument (-z))

theorem longitude_eq (z : ℂ) :
    z = (longitude z).val * (longitude z).val * ((-‖z‖:ℝ):ℂ) := by
  by_cases h : z = 0
  · simp [h]
  rw [longitude,if_neg h,sqrtPhase_square,Complex.ofReal_neg,mul_neg]
  have k := recover_argument (-z)
  rw [norm_neg] at k
  rw [k,neg_neg]

def latitude (η : Circle) (H : Single) : ℂ :=
  ((H 0 0).re:ℂ) - ((conj (η.val*η.val)*H 0 1).re : ℂ)*Complex.I

def pitch (η : Circle) (H : Single) : Circle := sqrtPhase (argument (latitude η H))

def freeBasis (H : Single) : Single := basis (longitude (H 0 1)) (pitch (longitude (H 0 1)) H)

theorem latitude_eq (η t : Circle) :
    latitude η (basis η t * pauliZ * (basis η t)ᴴ) = t.val*t.val := by
  rw [axis_form,latitude]
  have c := conj_unit (times η η)
  change conj (η.val * η.val) * (η.val * η.val) = 1 at c
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply,← mul_assoc,c,one_mul,
    Complex.ofReal_re,Complex.neg_re,Complex.ofReal_neg,neg_mul,sub_neg_eq_add]
  exact Complex.re_add_im _

theorem pitch_eq {H : Single} {η t : Circle}
    (a : H = basis η t * pauliZ * (basis η t)ᴴ) :
    (pitch η H).val * (pitch η H).val = t.val * t.val := by
  rw [pitch,sqrtPhase_square,a,latitude_eq]
  simpa only [norm_mul,t.property,one_mul,Complex.ofReal_one,mul_one] using
    recover_argument (t.val*t.val)

theorem fixed_eq {H : Single} {η : Circle}
    (a : ∃ t, H = basis η t * pauliZ * (basis η t)ᴴ) :
    H = basis η (pitch η H) * pauliZ * (basis η (pitch η H))ᴴ := by
  obtain ⟨t,b⟩ := a
  rw [axis_form,pitch_eq b,← axis_form,b]

theorem free_eq {H : Single} (hs : Hᴴ=H) (hu : Un H) (ht : H.trace=0) :
    H = freeBasis H * pauliZ * (freeBasis H)ᴴ :=
  fixed_eq (polar_entry hs hu ht (longitude (H 0 1)) (-‖H 0 1‖) (longitude_eq _))

theorem free_su (H : Single) : freeBasis H ∈ SU B := LeftBorder.su_basis _ _

theorem free_diag {H : Single} (hs : Hᴴ=H) (hu : Un H) (ht : H.trace=0) :
    cov (freeBasis H) H = pauliZ := by
  have b := free_eq hs hu ht
  have r : (freeBasis H)ᴴ * freeBasis H = 1 := Sectors.un_of_su (free_su H)
  rw [cov]
  conv_lhs => lhs; rhs; rw [b]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_one]

end SU8.FrameChoice
