import SU8.ClosedFrame

/-! Exact equivalence between compatible physical bases and the
signed real polynomial system. No density or generic-frame premise
is used at the selected proxy. -/
open Matrix SU8.Reply SU8.PaperTests SU8.ProxyProgram SU8.Compiler
open SU8.ComplexTables SU8.FrameValues
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p : ℕ} {R : Input} {U : Proxy.M 7} {v : ExactTables.Vector} {D : ℝ}

theorem physical (h : Line v) (hn : Normal v U D) (z : ℝ) :
    PhysicalRoot U z ↔ Pair (equations v) z := by
  have ht := parameter_positive z
  rw [PhysicalRoot,affine h hn ht]
  simp only [finite_pass hn ht,valAt,inverse_chart,Pair]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨parameter z*a,ha⟩
  · rintro ⟨x,hx⟩
    exact ⟨x/parameter z,by rw [mul_div_cancel₀ _ ht.ne'];exact hx⟩

theorem Line.frames (h : Line v) (hn : Normal v U D) : Frames U (equations v) (tables v) :=
  ⟨endpoint h hn,physical h hn,orientation h hn⟩

theorem frames (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Frames (ProxyProgram.V p R) (equations (vector p R)) (source p R) :=
  (line hu h).frames (normalized hu h)

end SU8.ExactTables
