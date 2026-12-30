import SU8.DecisionCost
import SU8.TheoremTwo

/-! Charge the formula evaluation and the actual early exits. -/
open Polynomial SU8.BitCost SU8.Refinement SU8.RootFamily
noncomputable section
namespace SU8.IntegerProbe
set_option maxHeartbeats 1100000

theorem scan_mono {α : Type} {f g : α → ℕ} (h : ∀ a, f a ≤ g a)
    (stop : α → Bool) (l : List α) : scanBill stop f l ≤ scanBill stop g l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [scanBill,scanBill]
    exact Nat.add_le_add (h a) (by split;exact le_rfl;exact ih)

def perRoot (A e n k C v : ℕ) (f : ℤ[X]) (d : Digits) :=
  scanBill (fun i => (attempt k C v f d i).isSome) (charges A e n k C v)
    (Doubling.rounds (RationalDecision.target k C*v))

def actual (A e n k C v : ℕ) (f : ℤ[X]) (l : List Digits) :=
  scanBill (fun d => decide (decideRoot k C v f d = some 1)) (perRoot A e n k C v f) l

variable {n k C v : ℕ} {p f : ℤ[X]} {l : List Digits}

theorem dominate (A e n C : ℕ) (hv : 1 ≤ v) (hk : f.natDegree < k) (l : List Digits) :
    actual A e n k C v f l ≤
      RootScan.cost A e n (overhead k C) k C v f (l.map stream) := by
  induction l with
  | nil => exact le_rfl
  | cons d l ih =>
    rw [actual,scanBill,RootScan.cost,List.map_cons,scanBill]
    have a : decideRoot k C v f d = result k C v f (stream d) := by
      rw [decideRoot,attempt_eq hk];rfl
    rw [a,RootScan.passes]
    apply Nat.add_le_add
    · rw [perRoot,attempt_eq hk]
      exact scan_mono (price_bound A e n k C hv) _ _
    · split
      · exact le_rfl
      · exact ih

theorem quasi_linear (A e n C : ℕ) (hv : 1 ≤ v) (hk : f.natDegree < k)
    (hl : l.length ≤ 294) :
    actual A e n k C v f l ≤ fast (RootScan.factor A e n (overhead k C) k C) (e+1) v :=
  (dominate A e n C hv hk l).trans
    (RootScan.price _ _ _ _ _ _ hv f (by rwa [List.length_map]))

theorem operands {z : ℝ} {d : Digits} (h : Calibrated n k C) (hn : p.natDegree = n)
    (hp : p ≠ 0) (hz : value p z = 0) (hk : f.natDegree < k) (hv : 1 ≤ v)
    (h₁ : small p v) (h₂ : small f v) (ha : Accurate (stream d) z) (i : ℕ) :
    let w := width k v (C*v) (2^i)
    let x := env f k v (C*v) (2^i) (d (2^i))
    (∀ j, |x j| ≤ 2^w) ∧ height (weight (formulas k)*w) ((formulas k).map (run x)) := by
  have b := (h.2 p f v z hn hp hz hk hv h₁ h₂).1
  have e := ha (2^i)
  unfold stream at e
  push_cast at e
  have u := setup (k:=k) h₂ b e
  exact ⟨u,(book_bound (hv.trans (Nat.le_add_left v _)) u (tariff:=id) monotone_id _).2.1⟩

end SU8.IntegerProbe
