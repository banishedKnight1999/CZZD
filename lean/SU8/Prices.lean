import SU8.DivisionBits

/-! Closure properties of the binary operation bound. All constants
are independent of the input, its bit length and its precision. -/
open SU8.BitCost SU8.Division
namespace SU8.BitNetwork
set_option maxHeartbeats 850000

def Quasi (f : ℕ → ℕ) := ∃ A e, ∀ n, 1 ≤ n → f n ≤ fast A e n

variable {f g : ℕ → ℕ}

theorem Quasi.weaken (h : Quasi f) (e : ∀ n, 1 ≤ n → g n ≤ f n) : Quasi g := by
  obtain ⟨A,k,b⟩ := h
  exact ⟨A,k,fun n hn => (e n hn).trans (b n hn)⟩

theorem Quasi.linear (c : ℕ) : Quasi (fun n => c*n) :=
  ⟨c,0,by intro n _;simp [fast]⟩

theorem Quasi.constant (c : ℕ) : Quasi (fun _ => c) :=
  (linear c).weaken fun _ h => Nat.le_mul_of_pos_right _ h

theorem Quasi.mul (h : Quasi f) (c : ℕ) : Quasi (fun n => c*f n) := by
  obtain ⟨A,e,b⟩ := h
  exact ⟨c*A,e,fun n hn =>
    (Nat.mul_le_mul_left _ (b n hn)).trans_eq (by unfold fast;ac_rfl)⟩

theorem Quasi.add (h : Quasi f) (j : Quasi g) : Quasi (fun n => f n+g n) := by
  obtain ⟨A,k,b⟩ := h
  obtain ⟨B,l,c⟩ := j
  refine ⟨A+B,k+l,fun n hn => (Nat.add_le_add (b n hn) (c n hn)).trans ?_⟩
  unfold fast
  rw [add_mul,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem Quasi.log (h : Quasi f) : Quasi (fun n => rounds n*f n) := by
  obtain ⟨A,k,b⟩ := h
  refine ⟨A,k+1,fun n hn => (Nat.mul_le_mul_left _ (b n hn)).trans_eq ?_⟩
  unfold fast rounds
  rw [pow_succ];ac_rfl

theorem Quasi.scale (h : Quasi f) {c : ℕ} (hc : 1 ≤ c) : Quasi (fun n => f (c*n)) := by
  obtain ⟨A,k,b⟩ := h
  exact ⟨_,_,fun n hn => (b (c*n) (by nlinarith)).trans (fast_scale A k hc hn)⟩

theorem Quasi.fast_prod : Quasi (fast mulConstant 16) := ⟨_,_,fun _ _ => le_rfl⟩

theorem Quasi.division : Quasi divisionCost := by
  have h : Quasi fee := (fast_prod.scale (by decide : 1 ≤ 16)).add (linear 640)
  apply ((h.log.mul 4).add (h.mul 22)).weaken
  intro n _
  unfold divisionCost
  exact le_of_eq (by ring)

end SU8.BitNetwork
