import SU8.DivisorBlock

/-! A signed integer is transmitted by its low n bits. Modular addition and
multiplication do not require a sign test. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
def bits (n : ℕ) (x : ℤ) : ℕ := (x%2^n).toNat

theorem bits_int (n : ℕ) (x : ℤ) : (bits n x : ℤ) = x%2^n :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem bits_lt (n : ℕ) (x : ℤ) : bits n x < 2^n := by
  have e : (bits n x : ℤ) < 2^n := by rw [bits_int];exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast e

theorem bits_nonneg (h : 0 ≤ x) (hx : x < 2^n) : (bits n x : ℤ) = x := by
  rw [bits_int,Int.emod_eq_of_lt h hx]

theorem bits_neg (h : -(2^n) ≤ x) (hx : x < 0) : (bits n x : ℤ) = x+2^n := by
  rw [bits_int,← Int.add_emod_self (a:=x) (b:=2^n),Int.emod_eq_of_lt (by omega) (by omega)]

theorem bits_nat (h : k < 2^n) : bits n k = k := by
  apply Int.natCast_inj.mp
  exact bits_nonneg (by omega) (by exact_mod_cast h)

theorem cut_int (n a : ℕ) : (cut n a : ℤ) = a%((2:ℤ)^n) := by
  simp only [cut,Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat]

theorem bits_shrink (h : m ≤ n) (x : ℤ) : cut m (bits n x) = bits m x := by
  apply Int.natCast_inj.mp
  rw [cut_int,bits_int,bits_int,Int.emod_emod_of_dvd _ (pow_dvd_pow _ h)]

theorem bits_sum (n : ℕ) (x y : ℤ) :
    cut n (bits n x + bits n y) = bits n (x+y) := by
  apply Int.natCast_inj.mp
  rw [cut_int,Nat.cast_add,bits_int,bits_int,bits_int,← Int.add_emod]

theorem bits_product (n : ℕ) (x y : ℤ) :
    cut n (bits n x * bits n y) = bits n (x*y) := by
  apply Int.natCast_inj.mp
  rw [cut_int,Nat.cast_mul,bits_int,bits_int,bits_int,← Int.mul_emod]

theorem bits_shift (k m : ℕ) (x : ℤ) :
    bits (k+m) (2^k*x) = 2^k*bits m x := by
  apply Int.natCast_inj.mp
  rw [bits_int,pow_add,Int.mul_emod_mul_of_pos _ _ (by positivity),
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,bits_int]

theorem bits_drop (h : k+m ≤ n) (x : ℤ) :
    cut m (bits n (2^k*x)/2^k) = bits m x := by
  have e := bits_shrink h (2^k*x)
  rw [bits_shift] at e
  have w := congrArg (fun a => a/2^k) e
  dsimp only [cut] at w
  rw [pow_add,Nat.mod_mul_right_div_self,Nat.mul_div_cancel_left _ (by positivity)] at w
  exact w

end SU8.CommonDivisor
