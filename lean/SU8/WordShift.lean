import SU8.SignedFold

/-! A multiplication by a power of two costs one shifted copy and
a bounded number of additive operations, for every exponent. -/
namespace SU8.BinaryTransform
set_option maxHeartbeats 950000

def twistWord (b r x : ℕ) :=
  let i := r%(2*b)
  if i < b then fold b (x*2^i) else minus b 0 (fold b (x*2^(i-b)))

noncomputable section
variable {b : ℕ}

theorem fold_power (x : Word b) {i : ℕ} (hi : i ≤ b) :
    fold b (x.val*2^i) = ((2:Word b)^i*x).val := by
  rw [fold_val (Nat.mul_le_mul (small x) (Nat.pow_le_pow_right (by decide) hi)),
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val,mul_comm]

theorem twist_val (hb : 0 < b) (r : ℕ) (x : Word b) :
    twistWord b r x.val = ((2:Word b)^r*x).val := by
  rw [twistWord,truncate b r]
  split
  next e => exact fold_power _ e.le
  next e =>
    have h := Nat.mod_lt r (show 0 < 2*b by omega)
    have g : (2:Word b)^(r%(2*b)) = -(2^(r%(2*b)-b)) := by
      calc
        _ = (2:Word b)^b * 2^(r%(2*b)-b) := by rw [← pow_add,Nat.add_sub_of_le (le_of_not_gt e)]
        _ = _ := by rw [antipode,neg_one_mul]
    rw [fold_power _ (by omega : r%(2*b)-b ≤ b),g,neg_mul,← zero_sub]
    simpa only [ZMod.val_zero] using minus_val (0:Word b) (2^(r%(2*b)-b)*x)

end
end SU8.BinaryTransform
