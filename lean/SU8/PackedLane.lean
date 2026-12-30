import Mathlib.Tactic.Ring

/-! Carry-free modular arithmetic for the fixed residue calculation.
The mask extracts the quotient of every digit by 1009 at once.
All computations below use ordinary natural numbers. -/
namespace SU8.PackedLane
set_option maxHeartbeats 900000

def base : ℕ := 2^96
def scale : ℕ := 2^48
def magic : ℕ := (scale+1008)/1009
def repeatOne (n : ℕ) := (base^n-1)/(base-1)
def mask (n : ℕ) := repeatOne n * (scale-1)
def quot (n x : ℕ) := ((x*magic) >>> 48) &&& mask n
def reduce (n x : ℕ) := x % base^n - 1009*quot n x

theorem reciprocal {a : ℕ} (h : a < 2^32) : a*magic/scale = a/1009 := by
  unfold magic scale
  omega

theorem repeat_step (n : ℕ) : repeatOne (n+1) = 1+base*repeatOne n := by
  have h : base^n = 1+(base-1)*repeatOne n := by
    induction n with
    | zero => decide
    | succ m ih =>
      have t : base^(m+1) = 1+(base-1)*(1+base*repeatOne m) := by
        rw [pow_succ,ih]
        unfold base
        omega
      rw [t,show repeatOne (m+1) = (base^(m+1)-1)/(base-1) from rfl,t,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  have t : base^(n+1) = 1+(base-1)*(1+base*repeatOne n) := by
    rw [pow_succ,h]
    unfold base
    omega
  rw [repeatOne,t,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

theorem mask_step (n : ℕ) : mask (n+1) = scale-1+base*mask n := by
  rw [mask,repeat_step,mask]
  ring

theorem first_digit (n x : ℕ) : (x &&& mask (n+1)) % base = x % scale := by
  have l : scale-1 < 2^96 := by decide
  rw [mask_step,base,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    scale,Nat.and_two_pow_sub_one_eq_mod]
  rw [show (2:ℕ)^96=2^48*2^48 by decide,Nat.mod_mul_right_mod]

theorem tail_digits (n x : ℕ) :
    (x &&& mask (n+1)) / base = (x / base) &&& mask n := by
  have t : mask (n+1) / base = mask n := by
    rw [mask_step,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (by decide : scale-1 < base),zero_add]
  unfold base at t
  rw [base,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,t]

theorem quot_step (n a b : ℕ) (h : a < 2^32) :
    quot (n+1) (a+base*b) = a/1009 + base*quot n b := by
  have low : a*magic < base := by unfold magic scale base;omega
  have split : (a+base*b)*magic = a*magic+base*(b*magic) := by ring
  have cut : (a+base*b)*magic/scale/base = b*magic/scale := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm scale,← Nat.div_div_eq_div_mul,split,
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt low,zero_add]
  have lead : ((a+base*b)*magic/scale) % scale = a/1009 := by
    rw [← Nat.mod_mul_right_div_self,show scale*scale=base by decide,split,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,reciprocal h]
  unfold quot
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  change (((a+base*b)*magic/scale) &&& mask (n+1)) =
    a/1009 + base*((b*magic/scale) &&& mask n)
  rw [← Nat.mod_add_div (((a+base*b)*magic/scale) &&& mask (n+1)) base,
    first_digit,tail_digits,lead,cut]

theorem remainder_step (n a b : ℕ) (h : a < 2^32) :
    (a+base*b) % base^(n+1) = a+base*(b%base^n) := by
  have l : a < base := h.trans (by decide)
  rw [pow_succ',Nat.mod_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt l,zero_add]

theorem lane_step (n a b y : ℕ) (h : a < 2^32)
    (hb : b % base^n = y + 1009*quot n b) :
    (a+base*b) % base^(n+1) = (a%1009+base*y) + 1009*quot (n+1) (a+base*b) := by
  rw [remainder_step _ _ _ h,quot_step _ _ _ h,hb]
  have := Nat.mod_add_div a 1009
  unfold base
  omega

end SU8.PackedLane
