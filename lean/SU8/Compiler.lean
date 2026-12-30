import SU8.RootTests
import SU8.CompilerCost
import SU8.PackingBound

/-! Bounds for an ordered scan with a supplied family of sign tests.
TheoremTwoBit gives the bound for the full compiler on binary inputs. -/
open SU8.ReducedTransfer SU8.Encoding SU8.BitCost SU8.Budget SU8.Physical SU8.TransferK
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Compiler
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

variable {ι : Type} {V U R : Proxy.M 7} {s : Source} {p : ℕ}
variable {j : ℝ → Job ι} {x : ι → ℤ} {k : ℝ → ℕ} {v : ℕ}

/-- Inputs to the sign routine include a certificate for the index of
the requested algebraic number. -/
def Tests (V : Proxy.M 7) (s : Source) (j : ℝ → Job ι) (x : ι → ℤ) (k : ℝ → ℕ) (v : ℕ) :=
  ∀ y ∈ queue s, ∃ d : Test, TestLaw V s y d ∧ certified (j y) x (k y) v d.value

theorem theorem2_ordered (hp : 1 ≤ p) (hin : ‖R-U‖ ≤ 1/2^(p+37))
    (hV : FixedProxy.certified V) (hu : Proxy.frobenius (V-U) < eta p / 4096)
    (hr : Regular (blocks V)) (h : Agrees s) (m : s.branches) (law : ProjectionLaw V s)
    (hv : 1 ≤ v) (hw : ∀ i, |x i| ≤ 2^v) (tests : Tests V s j x k v) :
    (Algorithm.reduced s.data).natDegree = 294 ∧ (queue s).length ≤ 294 ∧
    (∃ z, (queue s).find? (testBit j x k v) = some z ∧ First V s z ∧
      0 < parameter z ∧ chart (parameter z) = z) ∧
    Rounded p R U V ∧ bits p = 63*p + 569 + 2*Nat.log 2 (p+1) := by
  obtain ⟨deg,_,z,hz,ht,hc,_,_,_,r⟩ := ordered hp hin hV hu hr h m law
  obtain ⟨n,e⟩ := scan_first h m hz hv hw tests
  exact ⟨deg,n,⟨z,e,hz,ht,hc⟩,r,bits_exact p⟩

/-- Compare the bisection cost with the fixed-degree solver bound
for the same ordered scan. -/
theorem search_cost (h : Agrees s) (m : s.branches)
    (A e B C : ℕ) (j : ℝ → Job ι) (x : ι → ℤ) (k : ℝ → ℕ)
    (hv : 1 ≤ v)
    (slow : ∀ a ∈ queue s, slowSize A (j a) ≤ B)
    (quick : ∀ a ∈ queue s, fastConst A e (j a) ≤ C) :
    scanBill (testBit j x k v) (fun y => slowBill A (j y) x (k y) v) (queue s) ≤ 294*B*v^3 ∧
    scanBill (testBit j x k v) (fun y => fastBill A e (j y) v) (queue s) ≤ fast (294*C) e v := by
  have hn : (queue s).length ≤ 294 := by
    rw [queue,Finset.length_sort]
    exact Algorithm.root_count (real_factors (h.factors (h.orders m)))
  exact scan_cost A e j k x _ _ hv hn slow quick

end SU8.Compiler
