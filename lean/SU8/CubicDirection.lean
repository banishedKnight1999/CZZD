import SU8.CubicChart
import SU8.ParamLine

/-! The first real projective root of the input cubic, with
positive normalization in the finite chart. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open scoped Classical
variable {g : Data}

def HasFinite (g : Data) := ∃ r, cubic g 1 r = 0

def chart (g : Data) (h : Valid g) : ℝ :=
  if t : HasFinite g then (earliest_exists id (finite_roots h) t).choose else 0

theorem first (h : Valid g) (t : HasFinite g) :
    Earliest id (fun r => cubic g 1 r = 0) (chart g h) := by
  rw [chart,dif_pos t]
  exact (earliest_exists id (finite_roots h) t).choose_spec

theorem infinity (g : Data) (t : ¬ HasFinite g) : cubic g 0 1 = 0 := by
  obtain ⟨a,b,h,c⟩ := RightAlignment.root g.s g.x g.y (scalarRow g.t)
  change cubic g a b = 0 at c
  by_cases e : a = 0
  · subst a
    have u : b ≠ 0 := by intro w;norm_num [w] at h
    have v := homogeneous g 0 1 b
    rw [mul_zero,mul_one,c] at v
    exact (mul_eq_zero.mp v.symm).resolve_left (pow_ne_zero _ u)
  rw [dehomogenize g e] at c
  exact (t ⟨b/a,(eval_chart g _).symm.trans
    ((mul_eq_zero.mp c).resolve_left (pow_ne_zero _ e))⟩).elim

def direction (g : Data) (h : Valid g) : Circle :=
  if HasFinite g then ParamLine.half (chart g h) else imaginary

theorem solves (h : Valid g) :
    cubic g (direction g h).val.re (direction g h).val.im = 0 := by
  by_cases t : HasFinite g
  · rw [direction,if_pos t]
    let r := chart g h
    have v := homogeneous g 1 r (Real.sqrt (1+r^2))⁻¹
    rw [(first h t).1,mul_zero,mul_one,inv_mul_eq_div] at v
    simpa only [ParamLine.half,one_div] using v
  rw [direction,if_neg t]
  exact infinity g t

theorem unit_direction (h : Valid g) :
    (direction g h).val.re^2 + (direction g h).val.im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,(direction g h).property,one_pow]

end SU8.InputCubic
