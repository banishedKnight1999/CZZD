import SU8.SectorPhaseLift

/-! The two square roots fix the first three target phases.
Their product determines the fourth. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FinalSectors
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U V W X Y F₀ F₁ : Single} {p q t r k u v : Circle}
theorem phases (p q t : Circle) :
    let u := alpha p q
    let v := sigma8 p q t
    let w := gamma p q t
    u.val * v.val * w.val = p.val ∧
      u.val * conj v.val * conj w.val = q.val ∧
      conj u.val * v.val * conj w.val = Complex.I * t.val * conj q.val ∧
      conj u.val * conj v.val * w.val = -Complex.I * conj t.val * conj p.val := by
  let u := alpha p q
  let v := sigma8 p q t
  let w := gamma p q t
  have a : u.val*u.val=p.val*q.val := alpha_eq _ _
  have b : v.val*v.val=p.val*(Complex.I*t.val*conj q.val) := sigma_eq _ _ _
  have c : w.val=p.val*conj (u.val*v.val) := rfl
  have d : conj w.val=conj p.val*(u.val*v.val) := by rw [c,map_mul,starRingEnd_self_apply]
  have r := congrArg (starRingEnd ℂ) a
  have s := congrArg (starRingEnd ℂ) b
  simp only [map_mul,Complex.conj_I,starRingEnd_self_apply] at r s
  change u.val * v.val * w.val = p.val ∧
      u.val * conj v.val * conj w.val = q.val ∧
      conj u.val * v.val * conj w.val = Complex.I * t.val * conj q.val ∧
      conj u.val * conj v.val * w.val = -Complex.I * conj t.val * conj p.val
  rw [d,c,map_mul]
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = p.val * (conj u.val * u.val) * (conj v.val * v.val) := by ring
      _ = _ := by rw [conj_unit,conj_unit,mul_one,mul_one]
  · calc
      _ = conj p.val * (u.val*u.val) * (conj v.val*v.val) := by ring
      _ = _ := by rw [a,conj_unit,mul_one,← mul_assoc,conj_unit,one_mul]
  · calc
      _ = conj p.val * (v.val*v.val) * (conj u.val*u.val) := by ring
      _ = _ := by rw [b,conj_unit,mul_one,← mul_assoc,conj_unit,one_mul]
  · calc
      _ = p.val * (conj u.val * conj u.val) * (conj v.val * conj v.val) := by ring
      _ = -Complex.I * conj t.val * conj p.val *
          (conj p.val*p.val) * (conj q.val*q.val) := by rw [r,s];ring
      _ = _ := by rw [conj_unit,conj_unit,mul_one,mul_one]

end SU8.FinalSectors
