import SU8.FermatWords

/-! Arithmetic of transform words. Addition and subtraction need
one comparison. A product of two words is reduced by subtracting
the upper half from the lower half. -/
namespace SU8.BinaryTransform
set_option maxHeartbeats 950000

def plus (b x y : ℕ) := if x+y < modulus b then x+y else x+y-modulus b
def minus (b x y : ℕ) := if y ≤ x then x-y else x+modulus b-y
def fold (b x : ℕ) := minus b (x % 2^b) (x / 2^b)

noncomputable section

variable {b : ℕ}

theorem small (x : Word b) : x.val ≤ 2^b :=
  Nat.le_of_lt_succ (ZMod.val_lt x)

theorem read {a : ℕ} (h : a < modulus b) (x : Word b) (e : (a:Word b) = x) :
    a = x.val := by rw [← e,ZMod.val_natCast,Nat.mod_eq_of_lt h]

theorem plus_val (x y : Word b) : plus b x.val y.val = (x+y).val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [plus]
  split
  next e =>
    apply read e
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  next e =>
    apply read (by omega)
    rw [Nat.cast_sub (le_of_not_gt e),ZMod.natCast_self,Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,sub_zero]

theorem minus_val (x y : Word b) : minus b x.val y.val = (x-y).val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [minus]
  split
  next e =>
    apply read (by omega)
    rw [Nat.cast_sub e,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  next e =>
    apply read (by omega)
    rw [Nat.cast_sub (by omega : y.val ≤ x.val+modulus b),Nat.cast_add,ZMod.natCast_self,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,add_zero]

theorem fold_val {a : ℕ} (h : a ≤ 2^b*2^b) :
    fold b a = (a : Word b).val := by
  have ht : 0 < (2:ℕ)^b := by positivity
  have hl : a%2^b < modulus b := (Nat.mod_lt a ht).trans (Nat.lt_succ_self _)
  have hh : a/2^b < modulus b := by
    apply (Nat.div_lt_iff_lt_mul ht).mpr
    rw [modulus,Nat.succ_mul]
    omega
  have e := minus_val (b:=b) (a % 2^b : ℕ) (a / 2^b : ℕ)
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hh] at e
  rw [fold,e]
  congr 1
  have hk := congrArg (Nat.cast : ℕ → Word b) (Nat.mod_add_div a (2^b))
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,antipode,neg_one_mul,
    ← sub_eq_add_neg] at hk
  exact hk

theorem mul_val (x y : Word b) : fold b (x.val*y.val) = (x*y).val := by
  rw [fold_val (Nat.mul_le_mul (small x) (small y)),Nat.cast_mul,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

end
end SU8.BinaryTransform
