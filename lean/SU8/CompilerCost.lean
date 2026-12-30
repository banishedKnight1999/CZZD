import SU8.BitCost

/-! Worst-case composition in the BitCost model. The price of an
ordered sign scan is independent of the first successful index. A
fast tariff charges the fixed-degree solver separately from the slow
bisection implementation. -/
open SU8.BitCost
noncomputable section
namespace SU8.Compiler
variable {ι α : Type}

theorem sum_cap {l : List α} {f : α → ℕ} {K : ℕ}
    (h : ∀ a ∈ l, f a ≤ K) : (l.map f).sum ≤ l.length*K := by
  have e := List.sum_le_card_nsmul (l.map f) K (by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact h x hx)
  simpa only [List.length_map,smul_eq_mul] using e

theorem scan_cost (A e : ℕ) (job : α → Job ι) (rank : α → ℕ)
    (x : ι → ℤ) (accept : α → Bool) (l : List α) {v B C : ℕ}
    (hv : 1 ≤ v) (n : l.length ≤ 294)
    (s : ∀ a ∈ l, slowSize A (job a) ≤ B)
    (f : ∀ a ∈ l, fastConst A e (job a) ≤ C) :
    scanBill accept (fun a => slowBill A (job a) x (rank a) v) l ≤ 294*B*v^3 ∧
    scanBill accept (fun a => fastBill A e (job a) v) l ≤ fast (294*C) e v := by
  obtain ⟨k,rfl⟩ : ∃ k, v = k+1 := ⟨v-1,by omega⟩
  obtain ⟨a,b⟩ := schedule_bound A e k job rank x accept l
  have u := (sum_cap (f:=fun a => slowSize A (job a)) s).trans (Nat.mul_le_mul_right B n)
  have w := (sum_cap (f:=fun a => fastConst A e (job a)) f).trans (Nat.mul_le_mul_right C n)
  exact ⟨a.trans (Nat.mul_le_mul_right _ u),
    b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ w))⟩

/-- Charge L-bit input only once. v may account for both the
proxy-entry bound 32p+1792 and any fixed extra bits of precision. -/
theorem combine_cost {A e C L p v core setup D : ℕ} (hd : 1 ≤ D) (hv : v ≤ D*(p+1))
    (hc : core ≤ fast C e v) (hs : setup ≤ fast A e (L+p+1)) :
    setup+core ≤ fast (A+C*D*(Nat.log 2 D+2)^e) e (L+p+1) :=
  request_bound A e p L _ _ _
    ((hc.trans (fast_mono C e hv)).trans (fast_scale C e hd (Nat.succ_pos p))) hs

theorem proxy_width (p : ℕ) : 32*p+1792 ≤ 1792*(p+1) := by omega

theorem linear_input {A e L p D : ℕ} (h : L ≤ D*p) :
    fast A e (L+p+1) ≤ fast (A*(D+1)*(Nat.log 2 (D+1)+2)^e) e (p+1) := by
  have h' : L+p+1 ≤ (D+1)*(p+1) := by rw [Nat.add_mul,Nat.mul_add,one_mul];omega
  exact (fast_mono A e h').trans (fast_scale A e (Nat.succ_pos D) (Nat.succ_pos p))

end SU8.Compiler
