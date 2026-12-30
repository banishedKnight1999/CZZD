import SU8.RealRotation

/-! The cubic on a transfer line is the trace of the cube of the
actual first block, divided by the fixed clearing factor. -/
open Matrix SU8.SpinChart SU8.PolarPolynomial SU8.ExactTables SU8.ComplexTables
open SU8.TransferK SU8.RotatedBlocks SU8.ScaledGram
noncomputable section
namespace SU8.RealPlane
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
variable {V Vc : M 8 R} {g z a i ω t u : R}

theorem general_trace (hi : i^2 = -1) (h : Reciprocal V Vc g) (ht : Chart z ω t u)
    (hw : ω^2 = square z) (a : R) :
    let d := parts (signals i V Vc) z a
    (front d ω).trace = 0 ∧
      ((front d ω)^3).trace = scale R^3 * cubic (square z) d.h₀ d.h₁ := by
  let d := parts (signals i V Vc) z a
  let x := axis (signals i V Vc) z a
  have h₀ : d.h₀.trace = 0 := plane_trace _ _ _
  have h₁ : d.h₁.trace = 0 := by
    change (split z (combine (signals i V Vc) x)).h₁.trace = 0
    rw [combine_obs,split]
    dsimp only
    rw [trace_smul,add_comm,trace_add,h.obs_tr,smul_zero]
  have hf : (front d ω).trace = 0 := by simp [front,component,h₀,h₁]
  have hb : (back d ω).trace = 0 := by simp [back,component,h₀,h₁]
  have hs : SquareLaw (front d ω) (lower d (-ω)) (lower d ω) (back d ω)
      (scale R^4*ω^2*(g^2*normSq x)) := by
    apply square_law
    change rotated ω d * rotated ω d = _
    unfold d parts
    rw [combine_obs]
    exact ht.rotated_sq (h.obs_sq hi x)
  have he := hs.cubic_sum hf hb
  have hd : (front d ω*(front d ω*front d ω)).trace -
      (back d ω*(back d ω*back d ω)).trace = 2*scale R^3*cubic (square z) d.h₀ d.h₁ :=
    cubic_diff hw _ _
  refine ⟨hf,?_⟩
  change ((front d ω)^3).trace = scale R^3*cubic (square z) d.h₀ d.h₁
  rw [pow_succ',sq]
  apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
  linear_combination he+hd

theorem trace_cube {v : ExactTables.Vector} {U : Proxy.M 7} {D t : ℝ}
    (h : Normal v U D) (ht : t ≠ 0) (a : ℝ) :
    ((front (entry v t a) (width t:ℂ))^3).trace =
    scale ℂ^3 * (RealMarker.report (entry v t a) (square (Compiler.chart t:ℂ))).b :=
  (general_trace Complex.I_sq h.reciprocal (chart_at ht) (width_square ht) ((t*a:ℝ):ℂ)).2

end SU8.RealPlane
