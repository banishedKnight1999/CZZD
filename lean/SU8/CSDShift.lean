import SU8.CSDCoordinates

/-! Changing the reference eigenbasis rotates both
output blocks by the same unitary. This preserves the relative
matrix tested by the elimination. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber SU8.ParamLine SU8.Global SU8.Marker

open SU8.OrderedBasis

variable {d : Samples}

def Reference.move (r : Reference d) := r.Aᴴ * A0 d

theorem Reference.move_unit (r : Reference d) : Un r.move :=
  r.ha.adj.mul (A0_spectrum d).1

theorem Reference.first (r : Reference d) : r.A*r.move = A0 d := by
  rw [move,← Matrix.mul_assoc,r.ha.right,Matrix.one_mul]

theorem Reference.comm (r : Reference d) (f : ℝ → ℝ) :
    diagonal (tags (f ∘ CompilerRun.values d)) * r.move =
      r.move * diagonal (tags (f ∘ CompilerRun.values d)) := by
  have a := r.blocks.1
  rw [← r.values] at a
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases b : r.move i j = 0
  · rw [b,zero_mul,mul_zero]
  have e : CompilerRun.values d i = CompilerRun.values d j :=
    Complex.ofReal_injective (a.overlap (A0_spectrum d) i j b)
  simp only [tags,Function.comp_apply,e,mul_comm]

theorem Reference.gap_comm (r : Reference d) :
    diagonal (tags (sine r.u)) * r.move = r.move * diagonal (tags (sine r.u)) := by
  have e : gap ∘ CompilerRun.values d = sine r.u := by
    rw [r.values];exact funext (full_gap r.u)
  simpa only [e] using r.comm gap

theorem Reference.second (r : Reference d) : A1 d = r.B*r.move := by
  rw [A1,r.blocks.2,Matrix.mul_assoc _ r.Aᴴ,show r.Aᴴ*A0 d = r.move from rfl,
    Matrix.mul_assoc r.B _ r.move,r.gap_comm]
  simp only [Matrix.mul_assoc,r.inverse,Matrix.mul_one]

theorem A1_unit (d : Samples) : Un (A1 d) := by
  obtain ⟨r⟩ := reference d
  rw [r.second];exact r.hb.mul r.move_unit

theorem relative_zero (d : Samples) :
    Marker.F AxisTheorem.generators (A1 d*(A0 d)ᴴ) = 0 := by
  obtain ⟨r⟩ := reference d
  rw [r.second,← r.first,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc r.move,
    r.move_unit.right,Matrix.one_mul,r.zero]

theorem diag_prod (a b c e : M4) : diag2 a b * diag2 c e = diag2 (a*c) (b*e) := by
  simp [diag2,fromBlocks_multiply]

theorem diag_adj (a b : M4) : (diag2 a b)ᴴ = diag2 aᴴ bᴴ := by
  simp [diag2,fromBlocks_conjTranspose]

theorem Reference.central (r : Reference d) :
    diag2 r.move r.move * core (centerC d) (centerS d) =
      core (centerC d) (centerS d) * diag2 r.move r.move := by
  have e : centerC d*r.move = r.move*centerC d := r.comm cosPart
  have f : centerS d*r.move = r.move*centerS d := r.comm sinPart
  simp [diag2,Fiber.core,fromBlocks_multiply,e,f]

end SU8.CompilerRun
