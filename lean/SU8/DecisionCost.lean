import SU8.DecisionCircuit
import SU8.RootScan

/-! Account for the integer comparisons on a dyadic approximation.
Six word operations charge the three input shifts and the three tests. -/
open SU8.BitCost SU8.ResidualWidth SU8.RootFamily Polynomial SU8.Refinement
noncomputable section
namespace SU8.IntegerProbe
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

def ratio (k C : ℕ) := 1+C+2+(k+1+(C+3)*k)+1

def overhead (k C : ℕ) :=
  let N := weight (formulas k)
  max (N+6) (N*ratio k C+2)

def work (k C v κ : ℕ) := weight (formulas k)*width k v (C*v) κ+2

theorem word_bound (k C κ : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    work k C v κ ≤ overhead k C*(v+κ) := by
  have a : width k v (C*v) κ ≤ ratio k C * (v+κ) := by
    have h := Nat.le_mul_of_pos_right k hv
    have ha : width k v (C*v) κ ≤ κ+ (C+2+(k+1+(C+3)*k)+1)*v := by
      unfold width growth
      nlinarith
    refine ha.trans ?_
    unfold ratio
    ring_nf
    omega
  unfold work
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ a)
    (Nat.le_mul_of_pos_right 2 (show 0 < v+κ by omega))).trans ?_
  rw [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)

def charges (A e n k C v i : ℕ) :=
  let κ := 2^i
  ((formulas k).map (bill (fast A e) (width k v (C*v) κ))).sum +
    6*fast A e (work k C v κ) + fast A e (msw n v κ)

theorem price_bound (A e n k C : ℕ) {v : ℕ} (hv : 1 ≤ v) (i : ℕ) :
    charges A e n k C v i ≤ Doubling.price A e n (overhead k C) v i := by
  let κ := 2^i
  have w : 1 ≤ width k v (C*v) κ := hv.trans (Nat.le_add_left v _)
  have a := (book_bound (x:=fun _ : ℕ => 0) w (fun _ => by simp)
    (fast_mono A e) (formulas k)).2.2
  let W := msw n v κ + overhead k C*(v+κ)
  have h : work k C v κ ≤ W := (word_bound k C κ hv).trans (Nat.le_add_left _ _)
  have u : msw n v κ ≤ W := Nat.le_add_right _ _
  refine (Nat.add_le_add (Nat.add_le_add a le_rfl) le_rfl).trans ?_
  change weight (formulas k)*fast A e (work k C v κ) + 6*fast A e (work k C v κ) +
    fast A e (msw n v κ) ≤ (overhead k C+1)*fast A e W
  rw [← add_mul,add_mul (overhead k C) 1,one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (fast_mono A e h)) (fast_mono A e u)

abbrev Digits := ℕ → ℤ
def stream (d : Digits) (κ : ℕ) := (d κ:ℚ)/2^κ

def attempt (k C v : ℕ) (f : ℤ[X]) (d : Digits) (i : ℕ) :=
  answer k (env f k v (C*v) (2^i) (d (2^i)))

theorem attempt_eq {k : ℕ} {f : ℤ[X]} (hk : f.natDegree < k) (C v : ℕ) (d : Digits) :
    attempt k C v f d = trial k C v f (stream d) := by
  funext i
  rw [attempt,run_eq,matches_probe hk]
  rfl

def decideRoot (k C v : ℕ) (f : ℤ[X]) (d : Digits) :=
  Refinement.first (attempt k C v f d) (Doubling.rounds (RationalDecision.target k C*v))

def select (k C v : ℕ) (f : ℤ[X]) (l : List Digits) :=
  l.find? (fun d => decide (decideRoot k C v f d = some 1))

theorem scan_eq {k : ℕ} {f : ℤ[X]} (hk : f.natDegree < k) (C v : ℕ) (l : List Digits) :
    (select k C v f l).map stream = RootScan.select k C v f (l.map stream) := by
  rw [select,RootScan.select,List.find?_map]
  congr 2
  funext d
  rw [Function.comp_apply,RootScan.passes,decideRoot,attempt_eq hk]
  rfl

end SU8.IntegerProbe
