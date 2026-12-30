import SU8.DivisorStrip
import SU8.OddDivisor

/-! Place an odd operand first, run the signed reduction, then restore the common factor. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
open SU8.BitCost
open SU8.BitNetwork (Quasi)
def evenFirst := leq 1 (grab 1 0) (const 1 0)

def reorder (n : ℕ) := pair (mux n evenFirst (grab n 1) (grab n 0))
  (mux n evenFirst (grab n 0) (grab n 1))

def complete (n : ℕ) := mul (2*n) (.pipe (reorder n) (runOdd n)) (grab (2*n) 2)

theorem gcd_size {a b : ℕ} (u : a < 2^n) (v : b < 2^n) : Nat.gcd a b < 2^n := by
  by_cases e : a=0
  · simp [e,v]
  exact (Nat.gcd_le_left _ (by omega)).trans_lt u

theorem evenFirst_eval (t : Bus) :
    (val evenFirst t).testBit 0 = true ↔ t 0%2=0 := by
  rw [evenFirst,val_leq,val_grab,cut_cut,val_const,cut_zero,cut_zero,bit0,decide_eq_true_eq]
  rw [cut,pow_one]
  omega

theorem reorder_eval (a : Limited n w 1 t) :
    let u := (reorder n).run t
    u 0 < 2^n ∧ u 1 < 2^n ∧ u 0%2 = 1 ∧ Nat.gcd (u 0) (u 1) = Nat.gcd (t 0) (t 1) := by
  simp only [reorder,pair_zero,pair_one,val_mux,val_grab,cut_eq a.x,cut_eq a.y,evenFirst_eval]
  by_cases h : t 0%2 = 0
  · have g := a.active
    rw [pow_one,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero] at g
    simp only [if_pos h]
    exact ⟨a.y,a.x,by omega,Nat.gcd_comm _ _⟩
  simp only [if_neg h]
  exact ⟨a.x,a.y,by omega,trivial⟩

theorem complete_eval (hn : 1 ≤ n) (a : Limited n (2*n) 1 t) :
    val (complete n) t = measure t := by
  obtain ⟨x,y,h,e⟩ := reorder_eval a
  have l : val (.pipe (reorder n) (runOdd n)) t = Nat.gcd (t 0) (t 1) :=
    (val_pipe _ _ _).trans ((runOdd_eval hn x y h).trans e)
  have b := (gcd_size a.x a.y).trans_le
    (Nat.pow_le_pow_right (by decide) (show n ≤ 2*n by omega))
  obtain ⟨k,s,c⟩ := a.scale
  have g : t 2 < 2^(2*n) := s.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [complete,mul_eval (l.trans_lt b) (by rw [val_grab];exact cut_lt _ _),l,val_grab,
    cut_eq g,measure,mul_comm]

theorem complete_quasi : Quasi (fun n => (complete n).fee) := by
  apply ((runOdd_quasi.add (product_quasi.scale (by decide : 1 ≤ 2))).add
    (Quasi.linear 1000)).weaken
  intro n hn
  simp [complete,mul,reorder,evenFirst]
  omega

end SU8.CommonDivisor
