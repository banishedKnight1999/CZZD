import SU8.NewtonReciprocal

/-! The downward reciprocal gives a quotient at most one below
the exact Euclidean quotient. One comparison finishes division. -/
namespace SU8.Division
set_option maxHeartbeats 900000

variable {n a b k T D X : ℕ}

def candidate (n a D : ℕ) := a*inverse n D / unit n
def adjust (a D q : ℕ) := if (q+1)*D ≤ a then q+1 else q
def answer (n a D : ℕ) := adjust a D (candidate n a D)

theorem low (h : Valid n a D) : candidate n a D ≤ a/D := by
  apply (Nat.le_div_iff_mul_le h.pos).mpr
  apply Nat.le_of_mul_le_mul_right _ (unit_pos n)
  rw [Nat.mul_right_comm]
  calc
    _ ≤ a*inverse n D*D := Nat.mul_le_mul_right D (Nat.div_mul_le_self _ _)
    _ = a*(D*inverse n D) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (inverse_bound h.upper)

theorem high (h : Valid n a D) (e : 2^n ≤ D*2) : a/D < candidate n a D+2 := by
  have r := inverse_error h.upper e
  have p : 2*a ≤ unit n := by
    rw [mul_comm, ← pow_one 2]
    have f := Nat.mul_le_mul_right (2^1) h.bound.le
    rw [← pow_add] at f
    exact f.trans (Nat.pow_le_pow_right (by decide) (by unfold precision;omega))
  have g : a*gap (unit n) D (inverse n D) ≤ D*unit n :=
    (Nat.mul_le_mul_left _ r).trans ((show a*(2*D) = D*(2*a) by ac_rfl).le.trans
      (Nat.mul_le_mul_left _ p))
  have w : a*inverse n D < (candidate n a D+1)*unit n := by
    apply (Nat.div_lt_iff_lt_mul (unit_pos _)).mp
    exact Nat.lt_succ_self _
  apply (Nat.div_lt_iff_lt_mul h.pos).mpr
  apply Nat.lt_of_mul_lt_mul_right
  have z := Nat.mul_lt_mul_of_pos_right w h.pos
  calc
    a*unit n = a*inverse n D*D + a*gap (unit n) D (inverse n D) := by
      rw [mul_assoc,mul_comm (inverse _ _),← mul_add]
      unfold gap
      rw [Nat.add_sub_of_le (inverse_bound h.upper)]
    _ < (candidate n a D+1)*unit n*D + D*unit n := Nat.add_lt_add_of_lt_of_le z g
    _ = _ := by ring

theorem answer_eq (h : Valid n a D) (e : 2^n ≤ D*2) : answer n a D = a/D := by
  have s := low h
  have t := high h e
  unfold answer adjust
  simp only [← Nat.le_div_iff_mul_le h.pos]
  split <;> omega

def divide (n a b : ℕ) :=
  if b = 0 then 0 else
  let v := normalize n (rounds n) a b
  answer n v.1 v.2

theorem divide_eq (ha : a < 2^n) (hb : b < 2^n) : divide n a b = a/b := by
  by_cases h : b = 0
  · simp [divide,h]
  obtain ⟨u,v,e⟩ := normal ha hb (by omega)
  simp only [divide,h,if_false]
  exact (answer_eq u v).trans e

end SU8.Division
