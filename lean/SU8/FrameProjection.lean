import SU8.NoCross

/-! From an unsquared physical solution to the projection law. -/
open Polynomial SU8.Algorithm SU8.ReducedTransfer SU8.Compiler
noncomputable section
namespace SU8.PaperTests

structure Frames (V : Proxy.M 7) (a : Equations) (s : Source) : Prop where
  endpoint : ∀ x, ¬ Fits V 0 x
  physical : ∀ z, PhysicalRoot V z ↔ Pair a z
  orientation : OneSign (s.real.Q*s.real.E)

theorem projection {V : Proxy.M 7} {a : Equations} {s : Source} {c : ℝ}
    (h : Agrees s) (u : Coherent a s c) (f : Frames V a s) :
    ProjectionLaw V s := by
  refine ⟨f.endpoint,?_,fun t _ _ _ => avoids h f.orientation (chart t)⟩
  intro t x ht e
  have b : PhysicalRoot V (chart t) := ⟨x,by rw [inverse_parameter ht]; exact e⟩
  have z := hits _ ((f.physical _).mp b)
  rw [u.numerator,eval_mul,z,mul_zero]

end SU8.PaperTests
