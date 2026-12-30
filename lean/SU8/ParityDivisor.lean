import SU8.WordReduction

/-! Content removal for the integer interpolant. Divide by two when the second
integer is even. For two odd integers, choose the sign that gives a multiple of
four. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
theorem halve (hx : x%2 = 1) (a : d ∣ x) (b : d ∣ 2*y) : d ∣ y := by
  have e := dvd_sub (dvd_mul_of_dvd_left a y) (dvd_mul_of_dvd_left b (x/2))
  have h : x*y-2*y*(x/2) = y := by
    calc
      _ = (x-2*(x/2))*y := by ring
      _ = y := by rw [show x-2*(x/2) = 1 by omega,one_mul]
  rwa [h] at e

theorem quarter (hx : x%2 = 1) (a : d ∣ x) (b : d ∣ 4*y) : d ∣ y :=
  halve hx a (halve hx a (by rwa [show 2*(2*y)=4*y by ring]))

theorem same {u v : ℤ} (g : ∀ a : ℤ, (a ∣ x ∧ a ∣ y) ↔ (a ∣ u ∧ a ∣ v)) :
    Int.gcd x y = Int.gcd u v := by
  apply Nat.dvd_antisymm
  · obtain ⟨b,c⟩ := (g _).mp (And.intro (Int.gcd_dvd_left (a:=x) (b:=y)) Int.gcd_dvd_right)
    exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd b c)
  obtain ⟨b,c⟩ := (g _).mpr (And.intro (Int.gcd_dvd_left (a:=u) (b:=v)) Int.gcd_dvd_right)
  exact Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd b c)

theorem half_gcd (hx : x%2=1) (hy : y%2=0) :
    Int.gcd x (y/2) = Int.gcd x y := by
  have e : 2*(y/2) = y := by omega
  apply same
  intro a
  exact ⟨fun h => ⟨h.1,e ▸ dvd_mul_of_dvd_right h.2 2⟩,fun h =>
    ⟨h.1,halve hx h.1 (by rw [e];exact h.2)⟩⟩

def sigma (x y : ℤ) : ℤ := if (x+y)%4=0 then 1 else -1

theorem sigma_abs (x y : ℤ) : |sigma x y| = 1 := by unfold sigma;split <;> decide

theorem divisible (hx : x%2 = 1) (hy : y%2 ≠ 0) :
    4*((sigma x y*x+y)/4) = sigma x y*x+y := by
  unfold sigma
  split <;> simp <;> omega

theorem keep_gcd (hx : x%2=1) (hy : y%2 ≠ 0) :
    Int.gcd x ((sigma x y*x+y)/4) = Int.gcd x y := by
  apply same
  intro a
  constructor
  · rintro ⟨l,b⟩
    have h := dvd_mul_of_dvd_right b 4
    rw [divisible hx hy] at h
    exact ⟨l,(dvd_add_right (dvd_mul_of_dvd_right l _)).mp h⟩
  · rintro ⟨l,b⟩
    refine ⟨l,quarter hx l ?_⟩
    rw [divisible hx hy]
    exact dvd_add (dvd_mul_of_dvd_right l _) b

theorem swap_gcd (hx : x%2=1) (hy : y%2 ≠ 0) :
    Int.gcd y ((sigma x y*x+y)/4) = Int.gcd x y := by
  apply same
  intro a
  constructor
  · rintro ⟨l,b⟩
    have h := dvd_mul_of_dvd_right b 4
    rw [divisible hx hy] at h
    have f := (dvd_add_left l).mp h
    refine ⟨?_,l⟩
    unfold sigma at f
    split at f <;> simpa using f
  · rintro ⟨l,b⟩
    refine ⟨b,quarter (by omega) b ?_⟩
    rw [divisible hx hy]
    exact dvd_add (dvd_mul_of_dvd_right l _) b

end SU8.CommonDivisor
