import SU8.ProgramFields

/-! The two signs share one real rotation. Taking the ordered
square root on the unit circle determines the two exterior angles. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Emission
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.ExteriorPhase
def primary (x y : Circle) := sqrtPhase (Reconstruct.times x y)
def secondary (x y : Circle) := Reconstruct.times (Reconstruct.flip (primary x y)) x

theorem primary_ok (x y : Circle) :
    (primary x y).val * (secondary x y).val = x.val ∧
    (primary x y).val * conj (secondary x y).val = y.val := by
  let u := primary x y
  have hu : u.val * u.val = x.val * y.val := sqrtPhase_square _
  constructor
  · change u.val * (conj u.val * x.val) = x.val
    rw [← mul_assoc,mul_comm u.val,conj_unit,one_mul]
  change u.val * conj (conj u.val * x.val) = y.val
  rw [map_mul,starRingEnd_self_apply,← mul_assoc,hu,mul_comm x.val,mul_assoc,
    mul_comm x.val,conj_unit,mul_one]

def middleAngle {a b : ℂ} (h : Un (spin a b)) : Circle :=
  ⟨⟨‖a‖,‖b‖⟩,by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
    simpa only [pow_two] using row_norm h⟩

theorem euler_ok {a b : ℂ} (h : Un (spin a b)) :
    let u := primary (argument a) (argument b)
    let v := secondary (argument a) (argument b)
    let k := middleAngle h
    rotZ u * frame (rotY k) * rotZ v = spin a b ∧
    rotZ (Reconstruct.flip u) * frame (rotY k) * rotZ (Reconstruct.flip v) = spin (conj a) (conj b) := by
  let u := primary (argument a) (argument b)
  let v := secondary (argument a) (argument b)
  let k := middleAngle h
  obtain ⟨hu,hv⟩ := primary_ok (argument a) (argument b)
  have ha : u.val * v.val * (k.val.re:ℂ) = a := by
    rw [show u.val*v.val = (argument a).val from hu];exact recover_argument a
  have hb : u.val * conj v.val * (k.val.im:ℂ) = b := by
    rw [show u.val*conj v.val = (argument b).val from hv];exact recover_argument b
  refine ⟨real_sandwich ha hb,real_sandwich ?_ ?_⟩
  · simpa only [Reconstruct.flip,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) ha
  simpa only [Reconstruct.flip,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hb

theorem rowUnit (r s p : Circle) : Un (spin (rowA r s p) (rowB r s p)) := by
  rw [← basis_row oneC]
  exact ((basis_unit oneC r).adj.mul (z_unit p)).mul (basis_unit oneC s)

def lead (r s p : Circle) := primary (argument (rowA r s p)) (argument (rowB r s p))
def inner (r s p : Circle) := middleAngle (rowUnit r s p)
def trail (r s p : Circle) := secondary (argument (rowA r s p)) (argument (rowB r s p))

end SU8.Emission
