import SU8.DivisorWeight

/-! Four updates per input bit suffice. Once both weighted magnitudes are below one,
the odd first integer forces the second one to vanish. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
variable {s : State} {b : ℚ}

theorem Balanced.iterate (h : Balanced s b) (hx : s.x%2=1) (m : ℕ) :
    Balanced (steps s m) (decay^m*b) := by
  induction m with
  | zero => simpa [steps]
  | succ m ih => rw [steps,pow_succ',mul_assoc];exact ih.contract (steps_odd hx m)

theorem rate (hn : 1 ≤ n) (h : 4*n ≤ k) : decay^k * 2^n < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one decay_pos.le decay_lt.le h) (by positivity))
  rw [pow_mul,← mul_pow]
  exact pow_lt_one₀ (by unfold decay;norm_num) (by unfold decay;norm_num) (by omega)

theorem cost_nonzero (hx : x ≠ 0) (hd : d ≤ 0) : 1 ≤ weight d * mag x := by
  have hx₁ : (1:ℤ) ≤ |x| := by
    have := abs_pos.mpr hx
    omega
  have hx₂ : 1 ≤ mag x := by unfold mag; exact_mod_cast hx₁
  have hw : 1 ≤ weight d := by simpa [weight] using wflip hd
  exact one_le_mul_of_one_le_of_one_le hw hx₂

theorem Balanced.done (h : Balanced s b) (hx : s.x%2=1) (hb : b < 1) : s.y = 0 := by
  have pos : 0 < s.d := by
    by_contra! g
    exact (not_le.mpr hb) ((cost_nonzero (x:=s.x) (by omega) g).trans h.1)
  by_contra hy
  exact (not_le.mpr hb) ((cost_nonzero hy (by omega : -s.d ≤ 0)).trans h.2)

def beginAt (a b : ℕ) : State := ⟨a,b,0⟩

theorem finish {a b : ℕ} (hn : 1 ≤ n) (e : 4*n ≤ k)
    (ha : a < 2^n) (hb : b < 2^n) (h : a%2=1) :
    (steps (beginAt a b) k).x.natAbs = Nat.gcd a b := by
  have h₀ : (beginAt a b).x%2=1 := by unfold beginAt;dsimp;omega
  have g : Balanced (beginAt a b) (2^n) := by
    simp [Balanced,beginAt,weight,mag]
    exact ⟨by exact_mod_cast ha.le,by exact_mod_cast hb.le⟩
  have t := (g.iterate h₀ k).done (steps_odd h₀ k) (rate hn e)
  have w := steps_gcd h₀ k
  rw [t,Int.gcd_zero_right] at w
  simpa [beginAt,Int.gcd] using w

end SU8.CommonDivisor
