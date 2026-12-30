import SU8.RecoveredCoordinate

/-! The adjugate ratio equals the simultaneous cubic and
marker solution. This fixes the direction and the sign retained
by the real-root scan. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Polynomial SU8.Compiler SU8.Algorithm SU8.ReducedTransfer SU8.PaperTests
open SU8.CubicColumns SU8.Elimination SU8.ExactTables SU8.ComplexTables
attribute [local irreducible] program source

theorem pair_at_ratio {U : Proxy.M 7} {a : Equations} {s : Source} {z c : ℝ}
    (h : Agrees s) (m : s.branches) (a₀ : Coherent a s c) (f : Frames U a s)
    (q : First U s z) :
    let y := (item a 1).eval z / (item a 0).eval z
    (item a 0).eval z ≠ 0 ∧ ∃ r, 0 < r ∧ along 3 a.b z y = 0 ∧
      r^2 = along 4 a.q z y ∧ along 36 a.p₀ z y + r*along 34 a.p₁ z y = 0 := by
  have o := h.orders m
  have A := law h m a₀ q.1 (f.physical z)
  obtain ⟨hs,ha,hd⟩ := h.valid o
  have g : Factors s.real := real_factors (h.factors o)
  obtain ⟨hp,hp'⟩ := Projection.simple_transfer (exact_division g) (no_common_zero hd q.1)
    (no_common_zero ha q.1) q.1 (simple_root hs q.1)
  obtain ⟨hz,hz'⟩ := Projection.simple_transfer A.determinant A.left A.right hp hp'
  obtain ⟨d,u⟩ := Projection.denominator_of_simple A.evaluation hz hz'
  have l := leading_ne h o q.1 a₀.leading
  obtain ⟨b,e⟩ := ratio a c z l u
  obtain ⟨x,r,t,w,v,k⟩ := (f.physical z).mp q.2.1
  have j : Projection.cubic (test a c z).p x = 0 := by
    rw [along,eval_cubic (b:=specialize a.b z) l,mul_eq_zero] at w
    exact w.resolve_left l
  have eq := (Projection.signed_lift u d A.reduction
    (A.divisor _ ((Projection.lift_iff u d _).mpr rfl).1) x r).mp ⟨j,v,k⟩
  dsimp only
  rw [← eq.1.trans e]
  exact ⟨b,r,t,w,v,k⟩

theorem scales (d : Samples) :
    Normal (v d) (target d) (magnitude (digits d) (rawInput d)) := by
  obtain ⟨U,hu,h⟩ := d.2.property.2
  exact normalized hu h

theorem at_line (d : Samples) : Line (v d) := by
  obtain ⟨U,hu,h⟩ := d.2.property.2
  exact line hu h

theorem pair_recovered (d : Samples) :
    adj 0 d ≠ 0 ∧ ∃ r, 0 < r ∧ along 3 (equationsAt d).b (root d) (second d) = 0 ∧
      r^2 = along 4 (equationsAt d).q (root d) (second d) ∧
      along 36 (equationsAt d).p₀ (root d) (second d) +
        r*along 34 (equationsAt d).p₁ (root d) (second d) = 0 := by
  obtain ⟨U,hu,h⟩ := d.2.property.2
  exact pair_at_ratio (agrees hu h) (branches hu h) (ready hu h).2.2 (frames hu h) (firstAt d.1 d.2)

theorem passing (d : Samples) :
    FrameValues.passes (v d) (target d) (slope d) (some (second d / slope d)) := by
  rw [FrameValues.finite_pass (scales d) (slope_pos d)]
  have a : chart (slope d) = root d := inverse_chart _
  simp only [FrameValues.valAt,a,mul_div_cancel₀ _ (slope_pos d).ne']
  exact (pair_recovered d).2

end SU8.CompilerRun
