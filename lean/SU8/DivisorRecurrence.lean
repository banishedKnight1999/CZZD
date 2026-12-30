import SU8.DivisorFees

/-! At recursion depth r the two calls together have the same total width as their
parent. Bounding the charge at each depth costs one extra logarithm. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
open SU8.BitCost
open SU8.BitNetwork (Quasi)
theorem rescale {f g : ℕ → ℕ} (q : Quasi f) {c : ℕ} (hc : 1 ≤ c)
    (e : ∀ n, 1 ≤ n → 1 ≤ g n ∧ g n ≤ c*n) :
    Quasi (fun n => f (g n)) := by
  obtain ⟨A,d,h⟩ := q
  have v : Quasi (fast A d) := ⟨A,d,fun _ _ => le_rfl⟩
  exact (v.scale hc).weaken (fun n hn =>
    (h _ (e n hn).1).trans (fast_mono _ _ (e n hn).2))

theorem charge_quasi : Quasi charge := by
  have p := rescale (g:=fun n => n+n) product_quasi (by decide : 1 ≤ 2) (fun n hn => by dsimp;omega)
  have q := rescale (g:=fun n => n+n+2) product_quasi (by decide : 1 ≤ 4) (fun n hn => by dsimp;omega)
  apply (((p.mul 4).add (q.mul 8)).add (Quasi.linear 20000)).weaken
  intro n hn
  simp only [charge]
  omega

theorem level_rate :
    ∃ A e : ℕ, ∀ r : ℕ, charge (size r) ≤ 2^r*(A*(r+1)^e) := by
  obtain ⟨A,e,t⟩ := charge_quasi.scale (by decide : 1 ≤ 2)
  refine ⟨A,e,fun r => (t (2^r) (by positivity : 0 < (2:ℕ)^r)).trans_eq ?_⟩
  rw [fast,Nat.log_pow (by decide)]
  ac_rfl

theorem recurrence {A e K : ℕ}
    (q : ∀ r : ℕ, charge (size r) ≤ 2^r*(A*(r+1)^e)) (h : ℕ) (v : r ≤ K) :
    (jump h r).fee ≤ 2^r*(r+1)*(A*(K+1)^e+5000*(h+1)) := by
  let b := A*(K+1)^e+5000*(h+1)
  induction r with
  | zero =>
    rw [jump,pow_zero,one_mul,zero_add,one_mul]
    exact (leaf_fee h).trans (Nat.le_add_left _ _)
  | succ r ih =>
    rw [jump]
    apply (combine_fee _ _ (size_gt r)).trans
    have a := ih (by omega)
    have u := (q r).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : r+1 ≤ K+1) e)))
    have t : 2*h ≤ 2^r*(5000*(h+1)) :=
      le_trans (by omega : 2*h ≤ 5000*(h+1)) (Nat.le_mul_of_pos_left _ (by positivity))
    have l : charge (size r)+2*h ≤ 2^r*b := by
      unfold b;rw [mul_add]
      exact Nat.add_le_add u t
    change 2*(jump h r).fee+charge (size r)+2*h ≤ 2^(r+1)*(r+1+1)*b
    change (jump h r).fee ≤ 2^r*(r+1)*b at a
    rw [pow_succ]
    linarith [Nat.zero_le (2^r*b)]

end SU8.CommonDivisor
