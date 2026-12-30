import SU8.IntegerEnergy

/-! Use a single integer square root of the integer quotient.
The exact-square test compares with the original numerator. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
def roundedRoot (a d : ℕ) :=
  let r := Nat.sqrt (a/d)
  if d*r^2 = a then r else r+1

theorem rounded_iff {a d : ℕ} (h : 0 < d) (k : ℕ) :
    roundedRoot a d ≤ k ↔ a ≤ d*k^2 := by
  let r := Nat.sqrt (a/d)
  have l : d*r^2 ≤ a := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le h).mp (Nat.sqrt_le' _)
  have u : a < d*(r+1)^2 := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_sqrt' _)
  change (if d*r^2 = a then r else r+1) ≤ k ↔ _
  constructor
  · intro e
    split at e
    next v => exact v ▸ Nat.mul_le_mul_left d (Nat.pow_le_pow_left e 2)
    exact u.le.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left e 2))
  intro t
  have rk : r ≤ k := by
    by_contra! f
    have y := (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show k+1 ≤ r by omega) 2)).trans (l.trans t)
    have q : k^2 < (k+1)^2 := by nlinarith
    exact not_le.mpr (Nat.mul_lt_mul_of_pos_left q h) y
  split
  · exact rk
  next v =>
    rcases rk.eq_or_lt with e|f
    · exact False.elim (v (le_antisymm l (by rwa [e])))
    exact f

open SU8.Reply SU8.Budget

def tick (R : Input) (w : Code p) := roundedRoot (top R w) (bottom w)
def check (R : Input) (w : Code p) : ℚ :=
  (tick R w:ℚ) / 2^(p+17) + 140/2^(p+44)

theorem tick_eq (R : Input) (w : Code p) :
    tick R w = ⌈scale p * Real.sqrt (F (output w-inputGrid p (asMatrix R))^2)⌉₊ := by
  have e (k : ℕ) :
      tick R w ≤ k ↔ ⌈scale p * Real.sqrt (F (output w-inputGrid p (asMatrix R))^2)⌉₊ ≤ k := by
    have b : 0 < (bottom w:ℝ) := by exact_mod_cast bottom_pos w
    rw [tick,rounded_iff (bottom_pos w),ceiling_test (scale_pos p).le (sq_nonneg _)]
    change _ ↔ Encoding.energy p (asMatrix R) w ≤ _
    rw [← ratio,div_le_iff₀ b,mul_comm ((k:ℝ)^2)]
    norm_cast
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

theorem check_eq (R : Input) (w : Code p) :
    (check R w:ℝ) = Encoding.bound p (asMatrix R) (output w) := by
  simp only [check,tick_eq,Encoding.bound,certificate,scale,grid]
  push_cast
  rfl

end SU8.IntegerVerifier
