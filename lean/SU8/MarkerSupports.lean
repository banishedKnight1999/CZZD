import SU8.PhaseTestCosts
import SU8.LeftJoint

/-! Test the four basis quaternions before the twelve signed
Bell coincidences. In each two-coordinate support use the prescribed
normalized solution to the skew-coordinate equation. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SharedGate
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.SymPair SU8.Marker
variable {r : Rv} {m : Fin 4 → ℂ} {x y z : Circle}
abbrev Pairing := Single × Single
def accepts (r : Rv) (m : Fin 4 → ℂ) : Fin 16 → Prop
  | 0 => r 2 = 0
  | 1 => r 3 = 0
  | 2 => r 0 = 0
  | 3 => r 1 = 0
  | 4 => m 2 = m 1
  | 5 => m 2 = -m 1
  | 6 => m 3 = m 0
  | 7 => m 3 = -m 0
  | 8 => m 3 = m 1
  | 9 => m 3 = -m 1
  | 10 => m 2 = m 0
  | 11 => m 2 = -m 0
  | 12 => m 3 = m 2
  | 13 => m 3 = -m 2
  | 14 => m 1 = m 0
  | _ => m 1 = -m 0

def mix (a b : ℝ) (f : ℝ → ℝ → Pairing) : Pairing :=
  f (linear a b).val.re (linear a b).val.im

def trial (r : Rv) : Fin 16 → Pairing
  | 0 => (quat 1 0 0 0,quat 1 0 0 0)
  | 1 => (quat 0 1 0 0,quat 0 1 0 0)
  | 2 => (quat 0 0 1 0,quat 0 0 1 0)
  | 3 => (quat 0 0 0 1,quat 0 0 0 1)
  | 4 => mix (r 2) (r 1) fun u v => (quat u 0 0 v,quat u 0 0 v)
  | 5 => mix (-r 3) (r 0) fun u v => (quat 0 u v 0,quat 0 u v 0)
  | 6 => mix (r 2) (r 1) fun u v => (quat u 0 0 (-v),quat u 0 0 v)
  | 7 => mix (-r 3) (r 0) fun u v => (quat 0 u (-v) 0,quat 0 u v 0)
  | 8 => mix (-r 3) (r 1) fun u v => (quat 0 u 0 v,quat 0 u 0 v)
  | 9 => mix (r 2) (r 0) fun u v => (quat u 0 v 0,quat u 0 v 0)
  | 10 => mix (-r 3) (r 1) fun u v => (quat 0 u 0 (-v),quat 0 u 0 v)
  | 11 => mix (r 2) (r 0) fun u v => (quat u 0 (-v) 0,quat u 0 v 0)
  | 12 => mix (r 2) (-r 3) fun u v => (quat u v 0 0,quat u v 0 0)
  | 13 => mix (r 0) (r 1) fun u v => (quat 0 0 u v,quat 0 0 u v)
  | 14 => mix (r 2) (-r 3) fun u v => (quat u (-v) 0 0,quat u v 0 0)
  | _ => mix (r 0) (r 1) fun u v => (quat 0 0 u (-v),quat 0 0 u v)

def Fits (r : Rv) (m : Fin 4 → ℂ) (p : Pairing) : Prop :=
  p.1 ∈ SU B ∧ p.2 ∈ SU B ∧ (quatW r * p.2)ᵀ = quatW r * p.2 ∧
    (p.1 ⊗ₖ p.2) * toPair (diagonal m) = toPair (diagonal m) * (p.1 ⊗ₖ p.2)ᵀ

theorem prepare_values (a b c d e f g h : ℝ)
    (h₁ : a^2 + b^2 + c^2 + d^2 = 1) (h₂ : e^2 + f^2 + g^2 + h^2 = 1)
    (hy : r 2 * e - r 3 * f + r 0 * g + r 1 * h = 0)
    (he : table a b c d e f g h * diagonal m = diagonal m * table a b (-c) d e f (-g) h) :
    Fits r m (quat a b c d,quat e f g h) := by
  refine ⟨quat_su _ _ _ _ h₁,quat_su _ _ _ _ h₂,y_zero r e f g h hy,?_⟩
  have ht : (quat a b c d ⊗ₖ quat e f g h)ᵀ = (quat a b c d)ᵀ ⊗ₖ (quat e f g h)ᵀ := rfl
  dsimp only
  rw [ht,quat_transpose,quat_transpose,← table_eq,← table_eq,← pair_mul,← pair_mul,he]

theorem checked_mix (a b : ℝ) (f : ℝ → ℝ → Pairing)
    (h : ∀ u v, u^2+v^2=1 → a*u+b*v=0 → Fits r m (f u v)) :
    Fits r m (mix a b f) := by
  apply h _ _ _ (linear_zero a b)
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,(linear a b).property,one_pow]

end SU8.SharedGate
