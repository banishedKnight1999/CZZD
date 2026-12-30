import SU8.NaturalBits

/-! Bit-length identities for the register representation. Logarithms use the
physical length of a normalized string. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
theorem Canonical.bound (h : Canonical a) (v : read a < 2^n) : a.length ≤ n := by
  rcases h with e|e
  · rw [e];exact Nat.zero_le _
  by_contra! p
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ a.length-1 by omega)
  omega

theorem Canonical.digits (h : Canonical a) : a.length ≤ width (read a) :=
  h.bound (width_lt _)

theorem Canonical.log (h : Canonical a) : Nat.log 2 (read a) = a.length-1 := by
  have b := h.digits
  unfold width at b
  rcases h with e|e
  · simp [e,read]
  have g : read a ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) e)
  have q := Nat.pow_log_le_self 2 g
  have l : Nat.log 2 (read a) < a.length := by
    apply lt_of_not_ge
    intro f
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide) f).trans q)) (fits a)
  omega

theorem Canonical.pos (h : Canonical a) (v : a ≠ []) : 0 < read a :=
  lt_of_lt_of_le (by positivity) (h.resolve_left v)

def Holds (x : ℕ) (a : Digits) := read a = x ∧ Canonical a

theorem store_holds (a : Digits) : Holds (read a) (store a) :=
  ⟨read_store _,canonical _⟩

theorem Holds.short (h : Holds x a) : a.length ≤ width x := by
  rw [← h.1];exact h.2.digits

end SU8.IndexBits
