import SU8.TwoPass

/-! Read every exposed bit, including padding. After rounding the core budget
depends only on p. The combined estimate has one pair of constants for every L and
p. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Circuit SU8.Reply
namespace SU8.UniformCompiler
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {L p k n : ℕ}
open SU8.BitCost
open SU8.BitNetwork (Quasi)

def ingress (n : ℕ) := 386*(n+1)

def Loader.budget (b : Loader) (n : ℕ) := ingress n + (b.sheet n).fee + 1

def TwoPass.work (c : TwoPass) (L p : ℕ) :=
  c.reader.budget (L+p) + c.core.budget p

theorem Loader.budget_quasi (b : Loader) : Quasi b.budget := by
  apply (((Quasi.linear (386*2)).add b.quasi).add (Quasi.constant 1)).weaken
  intro n hn
  rw [Loader.budget,ingress]
  omega

theorem TwoPass.bounds (c : TwoPass) (L p : ℕ) (hp : 1 ≤ p) :
    (c.compile L p).valid ∧ ingress (L+p)+(c.compile L p).ticks ≤ c.work L p := by
  obtain ⟨g,h⟩ := build_bounds L p (c.sheet L p)
  have := Nat.log_le_self 2 p
  refine ⟨g,(Nat.add_le_add_left h _).trans ?_⟩
  rw [TwoPass.work,Loader.budget,Plan.budget,TwoPass.sheet,fee_pipe,WireFormat.size]
  omega

theorem TwoPass.rate (c : TwoPass) :
    ∃ C e, ∀ L p, 1 ≤ p → c.work L p ≤ fast C e (L+p) := by
  obtain ⟨B,l,h⟩ := c.core.budget_quasi
  have r : Quasi (fast B l) := ⟨B,l,fun _ _ => le_rfl⟩
  obtain ⟨A,e,g⟩ := c.reader.budget_quasi.add r
  exact ⟨A,e,fun L p hp => (Nat.add_le_add_left
    ((h p hp).trans (fast_mono B l (Nat.le_add_left _ L))) _).trans (g _ (by omega))⟩

theorem TwoPass.quasi (c : TwoPass) :
    ∃ C e, ∀ L p, 1 ≤ p → (c.compile L p).valid ∧
      (c.compile L p).ticks ≤ fast C e (L+p) := by
  obtain ⟨C,e,h⟩ := c.rate
  refine ⟨C,e,fun L p hp => ?_⟩
  obtain ⟨g,t⟩ := c.bounds L p hp
  exact ⟨g,(Nat.le_add_left _ _).trans (t.trans (h _ _ hp))⟩

end SU8.UniformCompiler
