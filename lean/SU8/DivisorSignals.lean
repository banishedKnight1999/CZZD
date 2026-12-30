import SU8.DivisorWindow

/-! The lowest two digits determine the exact divisibility test and the sign. A
comparison recovers the counter sign. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def testEven := leq 1 (grab 1 2) (const 1 0)

def switchRows (h : ℕ) := leq (h+3) (const (h+3) (2^h+1)) (grab (h+3) 0)

def signPin :=
  mux 4 (leq 2 (add 2 (grab 2 1) (grab 2 2)) (const 1 0)) (const 4 1) (const 4 15)

theorem zero_bits (n : ℕ) (v : ℤ) : bits n v = 0 ↔ v%2^n=0 := by
  rw [← bits_int]
  simp

theorem even_eval (a : Entry h 2 t s) :
    (val testEven t).testBit 0 = decide (s.y%2=0) := by
  rw [testEven,val_leq,val_const,val_grab,cut_cut,cut_zero,cut_zero,
    (a.trimmed (by decide : 1 ≤ 2)).rhs,bit0]
  simp [zero_bits]

theorem power3 (h : ℕ) : 2*2^h+2 < (2:ℕ)^(h+3) := by
  rw [pow_add];have : 0 < (2:ℕ)^h := by positivity
  norm_num;omega

theorem count_small (e : Enough h w s) :
    bias h s.d < 2^(h+3) :=
  (bias_spec e.clock).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem switch_eval (a : Entry h 2 t s) (e : Enough h 2 s) :
    (val (switchRows h) t).testBit 0 = decide (0 < s.d) := by
  rw [switchRows,val_leq,val_const,val_grab,cut_cut,cut_cut,a.count,
    cut_eq (show 2^h+1 < 2^(h+3) by have := power3 h;omega),cut_eq (count_small e),bit0]
  simp only [bias_pos e.clock]

theorem sign_eval (a : Entry h 2 t s) : val signPin t = bits 4 (sigma s.x s.y) := by
  rw [signPin,val_mux,val_leq,val_add,val_grab,val_grab,cut_cut,cut_cut,a.lhs,a.rhs,
    bits_sum,val_const,cut_zero,cut_zero,bit0]
  have g : bits 2 (s.x+s.y) ≤ 0 ↔ (s.x+s.y)%4=0 := by
    rw [Nat.le_zero,zero_bits]
    rfl
  by_cases u : (s.x+s.y)%4=0
  · rw [if_pos (decide_eq_true (g.mpr u)),val_const,sigma,if_pos u]
    decide
  · rw [if_neg (by simp [g,u]),val_const,sigma,if_neg u]
    decide

end SU8.CommonDivisor
