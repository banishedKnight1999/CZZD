import SU8.FirstShift

/-! All six minor identities in the real and imaginary
coordinates used by the right construction. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open SU8.RightAlignment SU8.Junction

def reCol (z : Triple) := xr (z 0) (z 1) (z 2)
def imCol (z : Triple) := yi (z 0) (z 1) (z 2)
def determinant (z : Triple) := minor (reCol z) (imCol z)
def Regular (z : Triple) := ∀ i j, i ≠ j → determinant z i j ≠ 0

def three (z : Triple) (h p : Fin 3) (c : Bool) :=
  (factor z (.inl h)).val.im * (factor z (.inr (p,false,c))).val.im *
    (factor z (.inr (p,true,c))).val.im

theorem Accepts.nonzero {z : Triple} (a : Accepts δ z) (s : Scale δ) (k : Check) :
    (factor z k).val.im ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by linarith [s.1]) (a k))

theorem Accepts.three {z : Triple} (a : Accepts δ z) (s : Scale δ)
    (h p : Fin 3) (c : Bool) : RegularShift.three z h p c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (a.nonzero s _) (a.nonzero s _)) (a.nonzero s _)

theorem minor01 (z : Triple) :
    2 * determinant z 0 1 = -three z 0 2 true := by
  simp [determinant,reCol,imCol,minor,xr,yi,three,factor,combine,component,
    low,high,quotient,Reconstruct.flip,Reconstruct.times,power,imaginary,pow_two]
  ring

theorem minor02 (z : Triple) :
    2 * determinant z 0 2 = -three z 1 1 true := by
  simp [determinant,reCol,imCol,minor,xr,yi,three,factor,combine,component,
    low,high,quotient,Reconstruct.flip,Reconstruct.times,power,imaginary,pow_two]
  ring

theorem minor03 (z : Triple) :
    2 * determinant z 0 3 = -three z 2 0 true := by
  simp [determinant,reCol,imCol,minor,xr,yi,three,factor,combine,component,
    low,high,quotient,Reconstruct.flip,Reconstruct.times,power,imaginary,pow_two]
  ring

theorem minor12 (z : Triple) :
    2 * determinant z 1 2 = three z 2 0 false := by
  simp [determinant,reCol,imCol,minor,xr,yi,three,factor,combine,component,
    low,high,quotient,Reconstruct.flip,Reconstruct.times,power,imaginary,pow_two]
  ring

theorem minor13 (z : Triple) :
    2 * determinant z 1 3 = three z 1 1 false := by
  simp [determinant,reCol,imCol,minor,xr,yi,three,factor,combine,component,
    low,high,quotient,Reconstruct.flip,Reconstruct.times,power,imaginary,pow_two]
  ring

theorem minor23 (z : Triple) :
    2 * determinant z 2 3 = three z 0 2 false := by
  simp [determinant,reCol,imCol,minor,xr,yi,three,factor,combine,component,
    low,high,quotient,Reconstruct.flip,Reconstruct.times,power,imaginary,pow_two]
  ring

theorem Accepts.regular {z : Triple} (a : Accepts δ z) (s : Scale δ) : Regular z := by
  have small (i j : Fin 4) (h : i < j) : determinant z i j ≠ 0 := by
    suffices k : 2 * determinant z i j ≠ 0 from fun g => k (by rw [g,mul_zero])
    fin_cases i <;> fin_cases j <;> try exact (absurd h (by decide))
    · change 2 * determinant z 0 1 ≠ 0;rw [minor01];exact neg_ne_zero.mpr (a.three s 0 2 true)
    · change 2 * determinant z 0 2 ≠ 0;rw [minor02];exact neg_ne_zero.mpr (a.three s 1 1 true)
    · change 2 * determinant z 0 3 ≠ 0;rw [minor03];exact neg_ne_zero.mpr (a.three s 2 0 true)
    · change 2 * determinant z 1 2 ≠ 0;rw [minor12];exact a.three s 2 0 false
    · change 2 * determinant z 1 3 ≠ 0;rw [minor13];exact a.three s 1 1 false
    · change 2 * determinant z 2 3 ≠ 0;rw [minor23];exact a.three s 0 2 false
  intro i j b
  rcases lt_or_gt_of_ne b with e|e
  · exact small i j e
  have k : determinant z i j = -determinant z j i := by unfold determinant minor;ring
  rw [k];exact neg_ne_zero.mpr (small j i e)

end SU8.RegularShift
