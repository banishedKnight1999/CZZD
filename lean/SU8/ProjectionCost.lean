import SU8.ProducedWord

/-! Extract the sphere coordinates and make the hemisphere and
nearest-integer decisions on the algebraic registers. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.OutputCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.CompilerRun SU8.Emission SU8.Encoding SU8.PhysicalAudit
open SU8.Rounding hiding digits
open SU8.Budget SU8.Reconstruct
open scoped Classical
variable {m n : ℕ}
def Bit (b : Samples → Bool) := B problem8 (fun i x => b ⟨i,x⟩)
def Integer (z : Samples → ℤ) := Z problem8 (fun i x => z ⟨i,x⟩)

theorem Bit.low : Bit (fun _ => false) := B.const problem8 false

theorem Bit.xor {x y : Samples → Bool} (h : Bit x) (g : Bit y) :
    Bit (fun d => (x d ^^ y d)) := B.binary h g Bool.xor

theorem Integer.real {x : Samples → ℤ} (h : Integer x) :
    Reg live (fun d => (x d:ℝ)) := Z.real h

theorem radix (k : ℕ) : Reg live (fun d => 2^(digits d+k)) := by
  apply online_iff.mpr
  apply (prec_linear.add (Linear.const _ k)).pow.cast.real.congr
  intro i x
  push_cast
  rfl

theorem cost_denom : Reg live (fun d => denom (digits d)) :=
  (radix 8).sub (Reg.one _)

theorem round_cost {x : Samples → ℝ} (h : Reg live x) :
    Integer (fun d => nearest (x d)) := by
  have u := (Reg.one live).div (Reg.two live)
  have a := (online_iff.mp (h.neg.add u)).floor.neg
  have b := (online_iff.mp (h.add u)).floor
  apply (Z.ite (test_iff.mp (h.lt (Reg.zero _))) a b).congr
  intro i t
  simp only [nearest,decide_eq_true_eq]

variable {x : Samples → Sphere m}

theorem negative_cost (h : Ok live x) : Bit (fun d => negative (x d)) :=
  test_iff.mp ((h.val.entry 0).real.lt (Reg.zero _))

theorem orient_cost (h : Ok live x) : Ok live (fun d => orient (x d)) := by
  apply Ok.subtype
  apply Ok.array
  intro j
  have t := (h.val.entry 0).real.lt (Reg.zero _)
  have v := (h.val.entry j).real
  apply Reg.ok
  apply (Reg.branch t v.neg v).congr
  intro d
  unfold orient
  split <;> rfl

theorem project_cost (h : Ok live x) (j : Fin m) :
    Reg live (fun d => project (x d) j) :=
  let a := (orient_cost h).val
  (a.entry j.succ).real.div ((Reg.one _).add (a.entry 0).real)

theorem digit_cost (h : Ok live x) (j : Fin m) :
    Integer (fun d => (Rounding.digits (digits d) (x d) j).val) :=
  round_cost (cost_denom.mul (project_cost h j))

end SU8.OutputCost
