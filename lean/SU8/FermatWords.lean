import SU8.TransformProduct

/-! Residue words modulo 2^b + 1. Twiddle multiplication and inverse
normalization are shifts followed by signed folding. -/
open Finset
noncomputable section
namespace SU8.BinaryTransform
set_option maxHeartbeats 900000

def modulus (b : ℕ) := 2^b + 1
instance (b : ℕ) : NeZero (modulus b) := ⟨Nat.succ_ne_zero _⟩
abbrev Word (b : ℕ) := ZMod (modulus b)

theorem antipode (b : ℕ) : (2:Word b)^b = -1 := by
  have e := ZMod.natCast_self (modulus b)
  change ((2^b+1:ℕ):Word b) = 0 at e
  push_cast at e
  exact eq_neg_of_add_eq_zero_left e

theorem cycle (b : ℕ) : (2:Word b)^(2*b) = 1 := by
  rw [mul_comm,pow_mul,antipode];ring

theorem truncate (b r : ℕ) : (2:Word b)^r = (2:Word b)^(r%(2*b)) := by
  conv => lhs;arg 2;rw [← Nat.mod_add_div r (2*b)]
  rw [pow_add,pow_mul,cycle,one_pow,mul_one]

def width (s : ℕ) := 4*2^s

def twist (s : ℕ) : Word (width s) := 2^4

theorem turn (s : ℕ) : Turn (s+1) (twist s) := by
  rw [Turn,twist,← pow_mul]
  exact antipode _

def adjust (s : ℕ) := 2*width s-(s+1)

theorem adjust_spec (s : ℕ) :
    (2:Word (width s))^(adjust s) * ((2^(s+1):ℕ):Word (width s)) = 1 := by
  have u : s+1 ≤ 2*width s := by unfold width;have := Nat.lt_two_pow_self (n:=s);omega
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,adjust,Nat.sub_add_cancel u,cycle]

def output (s : ℕ) (f g : ℕ → ℕ) (j : ℕ) : Word (width s) :=
  (2:Word (width s))^adjust s *
    convolve s (twist s) (fun i => f i) (fun i => g i) j

theorem output_spec (s : ℕ) (f g : ℕ → ℕ) {j : ℕ} (hj : j < 2^(s+1)) :
    output s f g j = ((coeff (2^s) f g j : ℕ) : Word (width s)) := by
  rw [output,coefficient (turn s) _ _ hj,← mul_assoc,adjust_spec,one_mul]
  simp [coeff,Nat.cast_sum,apply_ite Nat.cast]

theorem short (s : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i, f i ≤ 2^(2^s:ℕ)) (hg : ∀ i, g i ≤ 2^(2^s:ℕ)) (j : ℕ) :
    coeff (2^s) f g j < modulus (width s) := by
  have a : coeff (2^s) f g j ≤ ∑ _i ∈ range (2^s), ∑ _k ∈ range (2^s),
      (2:ℕ)^(2^s:ℕ)*2^(2^s:ℕ) := by
    exact sum_le_sum fun i _ => sum_le_sum fun k _ => by
      split
      · exact Nat.mul_le_mul (hf i) (hg k)
      · exact Nat.zero_le _
  simp only [sum_const,card_range,smul_eq_mul] at a
  apply Nat.lt_succ_of_le
  refine a.trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width;have := Nat.lt_two_pow_self (n:=s);omega)

theorem readout (s : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i, f i ≤ 2^(2^s:ℕ)) (hg : ∀ i, g i ≤ 2^(2^s:ℕ))
    {j : ℕ} (hj : j < 2^(s+1)) : (output s f g j).val = coeff (2^s) f g j := by
  rw [output_spec _ _ _ hj,ZMod.val_natCast,Nat.mod_eq_of_lt (short s f g hf hg j)]

end SU8.BinaryTransform
