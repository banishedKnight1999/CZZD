import SU8.SignalRegisters

/-! Use the positive normalization of the recovered input
direction. Both moment conditions and the unsquared sign test hold
for this particular axis. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.Plane SU8.RealPlane SU8.FrameValues SU8.Selection SU8.Compiler

def point (d : Samples) :=
  RealPlane.line (v d) (slope d) (some (second d / slope d))

def length (d : Samples) := Real.sqrt (∑ j, (point d j)^2)

theorem positive_norm (d : Samples) : 0 < ∑ j, (point d j)^2 := by
  have a : point d ≠ 0 := Plane.nonzero (transverse (at_line d)) (slope d) (some (second d / slope d))
  obtain ⟨j,t⟩ := Function.ne_iff.mp a
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero t⟩

theorem length_pos (d : Samples) : 0 < length d := Real.sqrt_pos.mpr (positive_norm d)

def axis (d : Samples) : S2 :=
  ⟨(length d)⁻¹ • point d,by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow,length]
    rw [Real.sq_sqrt (positive_norm d).le,inv_mul_cancel₀ (positive_norm d).ne']⟩

theorem fits (d : Samples) : Fits (target d) (slope d) (axis d) := by
  have a : point d = length d • (axis d).val :=
    (smul_inv_smul₀ (length_pos d).ne' _).symm
  have t := (scale_line (v:=v d) (z:=some (second d / slope d)) (t:=slope d)
    (x:=axis d) (length_pos d).ne' a).mp (passing d)
  refine ⟨⟨(trace_iff (scales d) _ _).mpr ?_,t.1⟩,t.2⟩
  simp only [axis,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rw [show ∑ j, point d j * tau (RealPlane.X (v d)) (RealPlane.Z (v d)) (slope d) j = 0
    from Plane.orthogonal (RealPlane.X (v d)) (RealPlane.Z (v d)) (slope d) (some (second d / slope d)),mul_zero]

theorem cross_cost : Ok live (fun d => e (RealPlane.X (v d)) (RealPlane.Z (v d))) := by
  apply Ok.array
  intro j
  have w (k l : Fin 3) := ((x_cost.entry k).mul (z_cost.entry l)).sub
    ((x_cost.entry l).mul (z_cost.entry k))
  fin_cases j
  · exact w 1 2
  · exact w 2 0
  · exact w 0 1

theorem tau_cost : Ok live (fun d => tau (RealPlane.X (v d)) (RealPlane.Z (v d)) (slope d)) := by
  apply Ok.array
  intro j
  exact (((Reg.two live).mul output_slope).ok.mul (x_cost.entry j)).add
    (((Reg.one live).sub (output_slope.pow 2)).ok.mul (z_cost.entry j))

theorem point_cost : Ok live point := by
  have w : Ok live (fun d => Plane.h (RealPlane.X (v d)) (RealPlane.Z (v d)) (slope d)) := by
    apply Ok.array
    intro i
    fin_cases i
    · exact tau_cost.entry 2
    · exact Reg.zero live
    · exact (tau_cost.entry 0).neg
  exact Ok.array fun j =>
    (cross_cost.entry j).add ((second_cost.div output_slope).ok.mul (w.entry j))

theorem live_sqrt {x : Samples → ℝ} (h : Reg live x) :
    Reg live (fun d => Real.sqrt (x d)) := (online_iff.mp h).sqrt

theorem length_cost : Reg live length :=
  live_sqrt (Reg.sum _ (w:=fun j d => (point d j)^2) (fun j _ => (point_cost.entry j).real.pow 2))

theorem axis_cost : Ok live axis :=
  Ok.subtype (Ok.array fun j => length_cost.inv.ok.mul (point_cost.entry j))

end SU8.CompilerRun
