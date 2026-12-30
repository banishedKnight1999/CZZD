import SU8.DivisorState

/-! Scale the two magnitudes by reciprocal powers of 4/5. The counter moves in the
direction that reduces both upper bounds. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
def decay : ℚ := 4/5
def weight (d : ℤ) := decay^d
def mag (x : ℤ) := ((|x| : ℤ) : ℚ)

theorem decay_pos : 0 < decay := by unfold decay;norm_num
theorem decay_lt : decay < 1 := by unfold decay;norm_num
theorem mag_nonneg (x : ℤ) : 0 ≤ mag x := by unfold mag;positivity
theorem wpos (d : ℤ) : 0 < weight d := zpow_pos decay_pos _
theorem wflip {u v : ℤ} (h : u ≤ v) : weight v ≤ weight u :=
  (zpow_right_strictAnti₀ decay_pos decay_lt).antitone h

theorem wnext (d : ℤ) : weight (d+1) = weight d*(4/5) := by
  rw [weight,weight,zpow_add₀ decay_pos.ne',zpow_one]
  rfl

theorem wprev (d : ℤ) : weight (d-1) = weight d*(5/4) := by
  rw [weight,weight,zpow_sub₀ decay_pos.ne',zpow_one,div_eq_mul_inv]
  congr 1
  unfold decay
  norm_num

theorem wadd (d : ℤ) : weight (d+2) = weight d*(16/25) := by
  rw [show d+2=d+1+1 by omega,wnext,wnext];ring

theorem wsub (d : ℤ) : weight (d-2) = weight d*(25/16) := by
  rw [show d-2=d-1-1 by omega,wprev,wprev];ring

def Balanced (s : State) (b : ℚ) :=
  weight s.d * mag s.x ≤ b ∧ weight (-s.d) * mag s.y ≤ b

variable {s : State} {b : ℚ}

theorem Balanced.nonneg (h : Balanced s b) : 0 ≤ b :=
  (mul_nonneg (wpos _).le (mag_nonneg _)).trans h.1

theorem rate_first (h : weight d * mag x ≤ b) :
    weight (d+2)*mag x ≤ decay*b := by
  rw [wadd,decay]
  have g : 0 ≤ b := (mul_nonneg (wpos _).le (mag_nonneg _)).trans h
  linarith

theorem rate_second (hx : x%2=1) (hy : y%2≠0)
    (e : weight d * mag x ≤ b) (g : weight d * mag y ≤ b) :
    weight (d-2)*mag (term x y) ≤ decay*b := by
  rw [wsub,decay]
  have t : 4*mag (term x y) ≤ mag x + mag y := by
    simp only [mag];exact_mod_cast term_le hx hy
  have j := mul_le_mul_of_nonneg_left t (wpos d).le
  have q : 0 ≤ b := (mul_nonneg (wpos _).le (mag_nonneg _)).trans e
  linarith

theorem Balanced.contract (h : Balanced s b) (hx : s.x%2=1) :
    Balanced (next s) (decay*b) := by
  have e := h.1
  have g := h.2
  unfold next
  split
  next hy =>
    have a : 2*mag (s.y/2) = mag s.y := by
      have t : 2*|s.y/2| = |s.y| := by
        rw [← abs_of_pos (by decide : (0:ℤ) < 2),← abs_mul,abs_of_pos (by decide : (0:ℤ) < 2),
          show 2*(s.y/2) = s.y by omega]
      simp only [mag];exact_mod_cast t
    constructor
    · change weight (s.d+1)*mag s.x ≤ _
      rw [wnext,decay];linarith
    · change weight (-(s.d+1))*mag (s.y/2) ≤ _
      rw [show -(s.d+1) = -s.d-1 by omega,wprev,decay,← show mag s.y / 2 = mag (s.y/2) by linarith]
      linarith [h.nonneg]
  next hy =>
    split
    next t =>
      have a := (mul_le_mul_of_nonneg_right (wflip (show -s.d ≤ s.d by omega))
        (mag_nonneg s.y)).trans g
      change weight (2-s.d)*mag s.y ≤ _ ∧ weight (-(2-s.d))*mag (term s.x s.y) ≤ _
      rw [show 2-s.d = -s.d+2 by omega,show -(-s.d+2) = s.d-2 by omega]
      exact ⟨rate_first g,rate_second hx hy e a⟩
    next t =>
      have a := (mul_le_mul_of_nonneg_right (wflip (show s.d ≤ -s.d by omega))
        (mag_nonneg s.x)).trans e
      change weight (s.d+2)*mag s.x ≤ _ ∧ weight (-(s.d+2))*mag (term s.x s.y) ≤ _
      rw [show -(s.d+2) = -s.d-2 by omega]
      exact ⟨rate_first e,rate_second hx hy a g⟩

end SU8.CommonDivisor
