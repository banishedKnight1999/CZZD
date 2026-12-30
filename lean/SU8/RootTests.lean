import SU8.OrderedCompiler
import SU8.BitCost

/-! Test the reduced roots in increasing order by the sign of the
recovered square root. The reduction and change of variables are
pointwise hypotheses; no assumption on simplicity or on a successful
candidate is made. -/
open SU8.Algorithm SU8.ReducedTransfer SU8.BitCost Polynomial
noncomputable section
namespace SU8.Compiler
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

structure Test where
  M : Matrix (Fin 3) (Fin 3) ℝ[X]
  p : Projection.Triple ℝ
  r : Projection.Triple ℝ
  P₀ : ℝ → ℝ
  P₁ : ℝ → ℝ
  q : ℝ → ℝ
  u : ℝ[X]
  v : ℝ[X]

def Test.value (d : Test) :=
  -d.P₀ (Projection.lift d.p d.r) / d.P₁ (Projection.lift d.p d.r)

def Test.solution (d : Test) :=
  ∃ x ρ : ℝ, 0 < ρ ∧ Projection.cubic d.p x = 0 ∧ ρ^2 = d.q x ∧ d.P₀ x + ρ*d.P₁ x = 0

variable {V : Proxy.M 7} {s : Source}

structure TestLaw (V : Proxy.M 7) (s : Source) (z : ℝ) (d : Test) : Prop where
  evaluation : (evalRingHom z).mapMatrix d.M = Projection.mult d.p d.r
  determinant : s.real.P * d.u = d.M.det * d.v
  left : eval z d.u ≠ 0
  right : eval z d.v ≠ 0
  reduction : Projection.Reduction d.p d.r d.P₀ d.P₁ d.q
  divisor : ∀ x, Projection.cubic d.p x = 0 → d.P₁ x ≠ 0
  frames : PhysicalRoot V z ↔ d.solution

theorem sign_test (h : Agrees s) (m : s.branches) {z : ℝ} {d : Test}
    (hz : eval z (reduced s.real) = 0) (a : TestLaw V s z d) :
    (Projection.mult d.p d.r).adjugate 2 0 ≠ 0 ∧
    (∃! x, Projection.cubic d.p x = 0 ∧ d.P₀ x ^ 2 - d.q x * d.P₁ x ^ 2 = 0) ∧
    (PhysicalRoot V z ↔ 0 < d.value) := by
  have o := h.orders m
  obtain ⟨hs,ha,hd⟩ := h.valid o
  have f : Factors s.real := real_factors (h.factors o)
  obtain ⟨b,c,e⟩ := recover f ha hs (no_common_zero hd hz) hz
    a.evaluation a.determinant a.left a.right a.reduction a.divisor
  exact ⟨b,c,a.frames.trans e⟩

def queue (s : Source) := (rootsOf s.real).sort (· ≤ ·)

theorem in_queue (h : Agrees s) (m : s.branches) (z : ℝ) :
    z ∈ queue s ↔ (reduced s.real).eval z = 0 := by
  have f : Factors s.real := real_factors (h.factors (h.orders m))
  rw [queue,Finset.mem_sort,rootsOf,Multiset.mem_toFinset,mem_roots (reduced_nonzero f)]
  rfl

theorem first_pass {l : List ℝ} (sorted : l.Pairwise (· < ·)) {z : ℝ} (hz : z ∈ l)
    (b : ℝ → Bool) (hp : b z = true) (least : ∀ x ∈ l, b x = true → z ≤ x) :
    l.find? b = some z := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp hz with rfl|h
    · exact List.find?_cons_of_pos hp
    · have neg : ¬b a = true := fun e => not_le.mpr (hf z h) (least a (by simp) e)
      rw [List.find?_cons_of_neg neg]
      exact ih ht h fun x hx => least x (by simp [hx])

variable {ι : Type}

def testBit (j : ℝ → Job ι) (x : ι → ℤ) (k : ℝ → ℕ) (v : ℕ) (z : ℝ) :=
  decide (classify (BitCost.trace (j z) x (k z) v).1 = 1)

theorem scan_first (h : Agrees s) (m : s.branches) {z : ℝ} (hz : First V s z)
    {j : ℝ → Job ι} {x : ι → ℤ} {k : ℝ → ℕ} {v : ℕ}
    (hv : 1 ≤ v) (hw : ∀ i, |x i| ≤ 2^v)
    (data : ∀ y ∈ queue s, ∃ d : Test, TestLaw V s y d ∧ certified (j y) x (k y) v d.value) :
    (queue s).length ≤ 294 ∧ (queue s).find? (testBit j x k v) = some z := by
  have eq (y : ℝ) (hy : y ∈ queue s) : testBit j x k v y = true ↔ PhysicalRoot V y := by
    obtain ⟨d,a,e⟩ := data y hy
    rw [testBit,decide_eq_true_eq,(execute hv hw e).2.1]
    exact (sign_test h m ((in_queue h m _).mp hy) a).2.2.symm
  have mem := (in_queue h m z).mpr hz.1
  refine ⟨?_,first_pass (Finset.sort_sorted_lt _) mem _ ((eq z mem).mpr hz.2.1) ?_⟩
  · rw [queue,Finset.length_sort];exact root_count (real_factors (h.factors (h.orders m)))
  · intro y hy ok;exact hz.2.2 y ((in_queue h m y).mp hy) ((eq y hy).mp ok)

end SU8.Compiler
