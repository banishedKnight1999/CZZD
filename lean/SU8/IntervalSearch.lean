import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Binary search with an explicit budget. It will first search
exponents, then positions inside one dyadic interval. -/
namespace SU8.Newton
set_option maxHeartbeats 850000

def search (f : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, h => (l,h)
  | j+1, l, h =>
    let m := (l+h)/2
    if f m then search f j m h else search f j l m

theorem width (f : ℕ → Bool) (k l h : ℕ) (e : l ≤ h) :
    let u := search f k l h
    l ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ h ∧ 2^k*(u.2-u.1)+1 ≤ h-l+2^k := by
  induction k generalizing l h with
  | zero => simp [search,e]
  | succ j ih =>
    rw [search]
    dsimp only
    let m := (l+h)/2
    have hl : l ≤ m := by dsimp [m];omega
    have hh : m ≤ h := by dsimp [m];omega
    split
    · obtain ⟨a,b,c,d⟩ := ih m h hh
      refine ⟨hl.trans a,b,c,?_⟩
      rw [pow_succ',mul_assoc]
      unfold m at *
      omega
    · obtain ⟨a,b,c,d⟩ := ih l m hl
      refine ⟨a,b,c.trans hh,?_⟩
      rw [pow_succ',mul_assoc]
      unfold m at *
      omega

theorem bracket {f : ℕ → Bool} {F : ℕ → ℝ} {r : ℝ}
    (e : ∀ i, f i = true ↔ F i < r) (k l h : ℕ) (hl : F l ≤ r) (hh : r ≤ F h) :
    let u := search f k l h
    F u.1 ≤ r ∧ r ≤ F u.2 := by
  induction k generalizing l h with
  | zero => exact ⟨hl,hh⟩
  | succ j ih =>
    rw [search]
    dsimp only
    split
    next h => exact ih _ _ ((e _).mp h).le hh
    next h => exact ih _ _ hl (le_of_not_gt (mt (e _).mpr h))

def index : ℕ → ℕ
  | 0 => 0
  | i+1 => 2^i

theorem double {l h : ℕ} (e : l ≤ h) (k : h ≤ l+1) :
    index h ≤ 1 ∨ index h ≤ 2*index l := by
  rcases e.eq_or_lt with rfl|lt
  · right;omega
  rw [show h = l+1 by omega]
  cases l with
  | zero => left;decide
  | succ l => right;rw [index,index,pow_succ']

theorem exponents (f : ℕ → Bool) (w : ℕ) :
    let u := search f (Nat.log 2 (w+1)+1) 0 (w+1)
    index u.2 ≤ 1 ∨ index u.2 ≤ 2*index u.1 := by
  let k := Nat.log 2 (w+1)+1
  have ht : w+1 < 2^k := Nat.lt_pow_succ_log_self (by decide) _
  have e := width f k 0 (w+1) (by omega)
  let u := search f k 0 (w+1)
  have hu : 2^k*(u.2-u.1)+1 ≤ w+1-0+2^k := e.2.2.2
  apply double e.2.1
  by_contra! bad
  have a : 2 ≤ u.2-u.1 := by change u.1+1 < u.2 at bad;omega
  have := Nat.mul_le_mul_left (2^k) a
  omega

end SU8.Newton
