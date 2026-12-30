import SU8.LogBudget

/-! If a size is quasi-linear, each address has logarithmic width. These estimates
remain uniform in both public arguments. -/
open SU8.Generator SU8.BitCost
open SU8.BitNetwork (Quasi)
namespace SU8.Serial
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

variable {L p k n : ℕ}
theorem width_factor (A e n : ℕ) :
    width (fast A e n) ≤ width A + width n + width n * e + 1 := by
  apply width_le
  rw [pow_add,pow_add,pow_mul]
  exact Nat.mul_lt_mul_of_lt_of_le
    (Nat.mul_lt_mul'' (width_lt A) (width_lt n))
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le e) (by positivity)

theorem light_address (A e : ℕ) :
    Light (fun n => width (fast A e n)) := by
  obtain ⟨a,k,h⟩ := (((Light.lit (width A)).add Light.digits).add
    (Light.digits.mul (Light.lit e))).add (Light.lit 1)
  exact ⟨a,k,fun n => (width_factor A e n).trans (h n)⟩

def Paid (f : ℕ → ℕ → ℕ) :=
  ∃ A e, ∀ L p, 1 ≤ p → f L p ≤ fast A e (L+p)

variable {f g : ℕ → ℕ → ℕ}

theorem Paid.of_quasi {z : ℕ → ℕ} (a : Quasi z)
    (b : ∀ L p, 1 ≤ p → f L p ≤ z (L+p)) : Paid f := by
  obtain ⟨A,e,h⟩ := a
  exact ⟨A,e,fun L p hp => (b L p hp).trans (h _ (by omega))⟩

theorem Paid.first {z : ℕ → ℕ} (a : Quasi z) :
    Paid (fun L p => z (L+p)) := of_quasi a (fun _ _ _ => le_rfl)

theorem Paid.next {z : ℕ → ℕ} (a : Quasi z) : Paid (fun _ p => z p) := by
  obtain ⟨A,e,h⟩ := a
  exact ⟨A,e,fun L p hp => (h p hp).trans (fast_mono A e (Nat.le_add_left _ L))⟩

theorem Paid.mono (a : Paid f) (b : ∀ L p, 1 ≤ p → g L p ≤ f L p) : Paid g := by
  obtain ⟨A,e,h⟩ := a
  exact ⟨A,e,fun L p hp => (b L p hp).trans (h _ _ hp)⟩

theorem Paid.const (a : ℕ) : Paid (fun _ _ => a) := first (Quasi.constant a)

theorem Paid.sum : Paid (fun L p => L+p) :=
  of_quasi (Quasi.linear 1) (fun _ _ _ => by simp)

theorem Paid.add (a : Paid f) (b : Paid g) : Paid (fun L p => f L p+g L p) := by
  obtain ⟨A,e,h⟩ := a
  obtain ⟨B,d,t⟩ := b
  have l : Quasi (fast A e) := ⟨_,_,fun _ _ => le_rfl⟩
  have r : Quasi (fast B d) := ⟨_,_,fun _ _ => le_rfl⟩
  exact of_quasi (l.add r) (fun L p hp => Nat.add_le_add (h L p hp) (t L p hp))

theorem Paid.scale (a : Paid f) (c : ℕ) : Paid (fun L p => c*f L p) := by
  obtain ⟨A,e,h⟩ := a
  have t : Quasi (fast A e) := ⟨_,_,fun _ _ => le_rfl⟩
  exact of_quasi (t.mul c) (fun L p hp => Nat.mul_le_mul_left c (h L p hp))

theorem Paid.address (a : Paid f) (b : Paid g) :
    Paid (fun L p => width (f L p)*g L p) := by
  obtain ⟨A,e,h⟩ := a
  obtain ⟨B,d,t⟩ := b
  have r : Quasi (fast B d) := ⟨_,_,fun _ _ => le_rfl⟩
  exact of_quasi ((light_address A e).quasi r)
    (fun L p hp => Nat.mul_le_mul (width_mono (h L p hp)) (t L p hp))

end SU8.Serial
