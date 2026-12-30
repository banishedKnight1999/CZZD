import SU8.UnsignedBits

/-! The only unused code in each signed field is the most
negative integer. It is outside the closed stereographic grid. -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def twos (a : Digit p) :=
  if a.val < 0 then (a.val+2^(p+9)).toNat else a.val.toNat

def signed (p v : ℕ) : ℤ :=
  if v < 2^(p+8) then (v:ℤ) else (v:ℤ)-2^(p+9)

def fieldBits (a : Digit p) := binary (p+9) (twos a)

theorem numeric_bounds (a : Digit p) : -(2:ℤ)^(p+8) < a.val ∧ a.val < 2^(p+8) := by
  have x : -radius p ≤ a.val := a.property.1
  have y : a.val ≤ radius p := a.property.2
  unfold radius at x y
  omega

theorem signed_spec (a : Digit p) :
    twos a < 2^(p+9) ∧ signed p (twos a) = a.val := by
  have b := numeric_bounds a
  have h : (2:ℤ)^(p+8) = ((2:ℕ)^(p+8):ℕ) := by norm_cast
  rw [twos,signed]
  rw [show p+9 = p+8+1 by omega,pow_succ (2:ℕ) (p+8),pow_succ (2:ℤ) (p+8)]
  split <;> split <;> omega

theorem unused (a : Digit p) : twos a ≠ 2^(p+8) := by
  intro e
  have h := (signed_spec a).2
  rw [e,signed,if_neg (lt_irrefl _),show p+9=p+8+1 by omega,pow_succ (2:ℤ)] at h
  push_cast at h
  have t := numeric_bounds a
  omega

theorem read_field (a : Digit p) (b : List Bool) :
    signed p (unsigned ((fieldBits a ++ b).take (p+9))) = a.val ∧
      (fieldBits a ++ b).drop (p+9) = b := by
  obtain ⟨t,e⟩ := signed_spec a
  rw [fieldBits,(split_binary _ _ _).1,(split_binary _ _ _).2,unsigned_binary _ _ t,e]
  exact ⟨rfl,rfl⟩

end SU8.WireFormat
