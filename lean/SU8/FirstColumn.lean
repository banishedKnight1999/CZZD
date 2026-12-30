import SU8.PauliTensor

/-! Rank-one extraction fixes the sign by the first nonzero
column. A zero coefficient matrix uses the first standard vector. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.OutputBoundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.RightPlane SU8.RightTilt SU8.LeftBorder
variable {x y z u v m n p q : V 3} {H Z K : Pair}
open SU8.QuaternionLift (cross perpendicular area cross_cost)
def first (H : Pair) : Fin 3 := if col H 0 = 0 then if col H 1 = 0 then 2 else 1 else 0
def chosen (H : Pair) := col H (first H)
def rowDir (H : Pair) := if chosen H = 0 then axis 0 else normalized (chosen H)
def projection (H : Pair) (u : V 3) : V 3 := fun j => u ⬝ᵥ col H j
def columnDir (H : Pair) := projection H (rowDir H)

theorem first_zero (h : chosen H = 0) (j : Fin 3) : col H j = 0 := by
  unfold chosen first at h
  split at h
  next a =>
    split at h
    next b => fin_cases j <;> assumption
    next b => exact (b h).elim
  next a => exact (a h).elim

theorem row_unit (H : Pair) : rowDir H ⬝ᵥ rowDir H = 1 := by
  unfold rowDir
  split
  · rw [axis_dot];simp [axis]
  next a => exact normalized_unit a

theorem project_tensor (x y u : V 3) : projection (tensor x y) u = (u ⬝ᵥ x) • y := by
  funext i
  rw [projection,col_tensor,dotProduct_smul,smul_eq_mul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem decompose (h : H = tensor x y) : H = tensor (rowDir H) (columnDir H) := by
  rw [columnDir]
  by_cases a : chosen H = 0
  · have b (j : Fin 3) := first_zero a j
    have t : projection H (rowDir H) = 0 := by
      funext i
      rw [projection,b,dotProduct_zero];rfl
    rw [t,tensor,mat_zero,kronecker_zero,h,tensor]
    by_cases c : x = 0
    · rw [c,mat_zero,zero_kronecker]
    have f : y = 0 := by
      funext i
      have k := b i
      rw [h,col_tensor] at k
      exact (smul_eq_zero.mp k).resolve_right c
    rw [f,mat_zero,kronecker_zero]
  have b : chosen H = y (first H) • x := by
    unfold chosen
    conv_lhs => arg 1;rw [h]
    rw [col_tensor]
  have d : y (first H) ≠ 0 := fun t => a (b.trans (by rw [t,zero_smul]))
  have r : ∃ s : ℝ, x = s • rowDir H := by
    refine ⟨(y (first H))⁻¹ * len (chosen H),?_⟩
    rw [rowDir,if_neg a,normalized,← smul_smul,smul_inv_smul₀ (len_pos a).ne',b,
      inv_smul_smul₀ d]
  obtain ⟨s,e⟩ := r
  have w : H = tensor (rowDir H) (s • y) := by
    rw [scale_tensor]
    exact h.trans (by rw [e,tensor_scale])
  conv_rhs => rhs;lhs;rw [w]
  rw [project_tensor,row_unit,one_smul]
  exact w

end SU8.OutputBoundary
