import SU8.CompilerPlan
import SU8.TreeClock

/-! The bound is uniform in the two public sizes and covers the entire output
including the verifier. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Encoding SU8.WireFormat
namespace SU8.UniformCompiler
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {L p k n : ℕ} {P : Type} {u : P → Bool} {t : Buffer P}
open SU8.BitNetwork (Quasi)
open SU8.BitCost

theorem column_quasi (hk : 1 ≤ k) (f : Fin n → Expr) :
    Quasi (fun m => (column ⟨m,k⟩ f).fee) := by
  induction n with
  | zero => exact Quasi.constant _
  | succ n ih =>
    apply (((lower_quasi hk layout (f 0)).add (ih (fun i => f i.succ))).add
      (Quasi.constant 1)).weaken
    intro m _
    rw [column,fee_pair]

theorem Plan.sheet_quasi (c : Plan) : Quasi (fun n => (c.sheet n).fee) := by
  have h := (lower_quasi c.pos layout c.check).add (column_quasi c.pos c.fields)
  have u := (lower_quasi c.pos layout c.sign).add (h.add (Quasi.constant 1))
  apply (u.add (Quasi.constant 1)).weaken
  intro n _
  rw [Plan.sheet,fee_pair,fee_pair]

def Plan.budget (c : Plan) (n : ℕ) := (c.sheet n).fee + 678*n

theorem Plan.budget_quasi (c : Plan) : Quasi c.budget :=
  c.sheet_quasi.add (Quasi.linear _)

theorem Plan.bound (c : Plan) (L p : ℕ) (hp : 1 ≤ p) :
    (c.compile L p).valid ∧ (c.compile L p).ticks ≤ c.budget (L+p) := by
  obtain ⟨g,h⟩ := build_bounds L p (c.sheet (L+p))
  refine ⟨g,h.trans ?_⟩
  have := Nat.log_le_self 2 p
  rw [Plan.budget,WireFormat.size]
  omega

theorem Plan.quasi (c : Plan) :
    ∃ C e, ∀ L p, 1 ≤ p → (c.compile L p).valid ∧
      (c.compile L p).ticks ≤ fast C e (L+p) := by
  obtain ⟨C,e,t⟩ := c.budget_quasi
  refine ⟨C,e,fun L p hp => ?_⟩
  obtain ⟨g,h⟩ := c.bound L p hp
  exact ⟨g,h.trans (t _ (by omega))⟩

end SU8.UniformCompiler
