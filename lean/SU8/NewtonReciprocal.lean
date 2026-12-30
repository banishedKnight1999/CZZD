import SU8.Reciprocal

/-! Two preliminary steps bring the residue inside the region
where each further step doubles the guaranteed precision. -/
namespace SU8.Division
set_option maxHeartbeats 900000

variable {n a b k T D X : ℕ}

theorem seed (h : D*X ≤ T) (ht : 0 < T) (hd : 12*D ≤ T)
    (e : 2*gap T D X ≤ T) : 3*gap T D (update T D X) ≤ T := by
  have r := rounding h ht
  have a := Nat.mul_le_mul e e
  rw [show 2*gap T D X*(2*gap T D X) = 4*(gap T D X*gap T D X) by ring] at a
  have b := Nat.mul_le_mul_right T hd
  rw [mul_assoc] at b
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [mul_assoc];omega

theorem second (h : D*X ≤ T) (ht : 0 < T) (hd : 12*D ≤ T)
    (e : 3*gap T D X ≤ T) : accurate T D (update T D X) 0 := by
  have r := rounding h ht
  have a := Nat.mul_le_mul e e
  rw [show 3*gap T D X*(3*gap T D X) = 9*(gap T D X*gap T D X) by ring] at a
  have b := Nat.mul_le_mul_right T hd
  rw [mul_assoc] at b
  right
  apply Nat.le_of_mul_le_mul_right _ ht
  rw [mul_assoc,mul_assoc]
  norm_num
  rw [← mul_assoc (gap _ _ _),mul_comm (gap _ _ _) 2,mul_assoc]
  omega

def step (T D X : ℕ) : ℕ → ℕ
  | 0 => X
  | j+1 => update T D (step T D X j)

theorem step_le (h : D*X ≤ T) (ht : 0 < T) (k : ℕ) : D*step T D X k ≤ T := by
  induction k with
  | zero => exact h
  | succ k ih => exact update_le ih ht

theorem step_accurate (h : D*X ≤ T) (ht : 0 < T) (hd : 12*D ≤ T)
    (e : 2*gap T D X ≤ T) (k : ℕ) : accurate T D (step T D X (k+2)) k := by
  induction k with
  | zero => exact second (update_le h ht) ht hd (seed h ht hd e)
  | succ k ih => exact advance (step_le h ht (k+2)) ht (by omega) ih

def precision (n : ℕ) := 4*n+8
def unit (n : ℕ) := 2^(precision n)
def first (n : ℕ) := 2^(3*n+8)
def iterations (n : ℕ) := rounds n + 4
def inverse (n D : ℕ) := step (unit n) D (first n) (iterations n + 2)

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit;positivity

theorem unit_eq (n : ℕ) : unit n = 2^n * first n := by
  unfold unit precision first
  rw [← pow_add, show 4*n+8 = n + (3*n+8) by omega]

theorem first_le (h : D < 2^n) : D*first n ≤ unit n := by
  rw [unit_eq];exact Nat.mul_le_mul_right _ h.le

theorem allowed (h : D < 2^n) : 12*D ≤ unit n := by
  have p : 12 ≤ first n := by
    exact (show 12 ≤ (2:ℕ)^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [unit_eq,mul_comm 12];exact Nat.mul_le_mul h.le p

theorem inverse_bound (h : D < 2^n) : D*inverse n D ≤ unit n :=
  step_le (first_le h) (unit_pos _) _

theorem inverse_error (h : D < 2^n) (e : 2^n ≤ D*2) :
    gap (unit n) D (inverse n D) ≤ 2*D := by
  have m : 2*gap (unit n) D (first n) ≤ unit n := by
    have w := Nat.mul_le_mul_right (first n) e
    rw [← unit_eq,mul_comm D 2,mul_assoc] at w
    unfold gap;omega
  have z := step_accurate (first_le h) (unit_pos _) (allowed h) m (iterations n)
  change accurate _ D (inverse n D) _ at z
  rcases z with r|r
  · exact r
  have c : precision n ≤ 2^(iterations n) := by
    have l : n < 2^(rounds n) := Nat.lt_pow_succ_log_self (by decide) n
    unfold precision iterations
    rw [pow_add];omega
  have g : 2*gap (unit n) D (inverse n D) ≤ 1 := by
    apply Nat.le_of_mul_le_mul_right _ (unit_pos n)
    rw [one_mul]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) c)).trans r
  omega

end SU8.Division
