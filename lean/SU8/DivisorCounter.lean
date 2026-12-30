import SU8.DivisorSignals

/-! The counter is kept in one biased register for the entire computation. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def countNext (h : ℕ) : Sheet :=
  let a := grab (h+3) 0
  mux (h+3) testEven (add (h+3) a (const (h+3) 1))
    (mux (h+3) (switchRows h)
      (sub (h+3) (const (h+3) (2*2^h+2)) a)
      (add (h+3) a (const (h+3) 2)))

theorem counter_spec (e : Enough h 2 s) :
    bias h (next s).d = if s.y%2=0 then bias h s.d+1 else
      if 0 < s.d then 2*2^h+2-bias h s.d else bias h s.d+2 := by
  have z : ((2^h:ℕ):ℤ) = 2^h := by push_cast;rfl
  have w : |(next s).d| < 2^h := (next_d _).trans_lt e
  have p := (bias_spec w).1
  have r := (bias_spec e.clock).1
  by_cases a : s.y%2=0
  · simp only [next,if_pos a] at p ⊢
    omega
  by_cases c : 0 < s.d
  · simp only [next,if_neg a,if_pos c] at p ⊢
    omega
  simp only [next,if_neg a,if_neg c] at p ⊢
  omega

theorem counter_eval (e : Enough h 2 s) (a : Entry h 2 t s) :
    val (countNext h) t = bias h (next s).d := by
  have t₀ := power3 h
  have t₁ : bias h s.d < 2*2^h := by
    have := (bias_spec e.clock).2
    rw [pow_succ] at this
    omega
  have t₂ : 1 < (2:ℕ)^(h+3) := by omega
  have t₃ : 2 < (2:ℕ)^(h+3) := by omega
  simp only [countNext,val_mux,val_add,val_sub,val_grab,val_const,cut_cut,
    even_eval a,switch_eval a e,a.count,cut_eq (count_small e),cut_eq t₂,cut_eq t₃,cut_eq t₀,
    cut_eq (show bias h s.d+1 < 2^(h+3) by omega),
    cut_eq (show bias h s.d+2 < 2^(h+3) by omega),
    cut_eq (show 2*2^h+2-bias h s.d < 2^(h+3) by omega),decide_eq_true_eq]
  rw [counter_spec e]
  split
  · rfl
  split <;> simp [cut_eq (show bias h s.d+2 < 2^(h+3) by omega),
    cut_eq (show 2*2^h+2-bias h s.d < 2^(h+3) by omega)]

end SU8.CommonDivisor
