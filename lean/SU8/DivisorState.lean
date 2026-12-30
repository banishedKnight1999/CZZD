import SU8.ParityDivisor

/-! The integer counter controls exchanges. Each update uses the low two bits and
the counter alone. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
structure State where
  x : ℤ
  y : ℤ
  d : ℤ

def term (x y : ℤ) := (sigma x y*x+y)/4

def next (s : State) : State :=
  if s.y%2=0 then ⟨s.x,s.y/2,s.d+1⟩
  else if 0 < s.d then ⟨s.y,term s.x s.y,2-s.d⟩ else ⟨s.x,term s.x s.y,s.d+2⟩

def steps (s : State) : ℕ → State
  | 0 => s
  | n+1 => next (steps s n)

variable {s : State}

theorem next_odd (h : s.x%2=1) : (next s).x%2=1 := by
  unfold next
  split
  · exact h
  split
  · change s.y%2=1;omega
  exact h

theorem next_d (s : State) : |(next s).d| ≤ |s.d|+2 := by
  have j := le_abs_self s.d
  have k := neg_le_abs s.d
  unfold next
  split
  · change |s.d+1| ≤ _;apply abs_le.mpr;omega
  split
  · change |2-s.d| ≤ _;apply abs_le.mpr;omega
  · change |s.d+2| ≤ _;apply abs_le.mpr;omega

theorem next_gcd (h : s.x%2=1) : Int.gcd (next s).x (next s).y = Int.gcd s.x s.y := by
  unfold next
  split
  next g => exact half_gcd h g
  next g =>
    split
    · exact swap_gcd h g
    · exact keep_gcd h g

theorem steps_add (s : State) (m n : ℕ) :
    steps s (m+n) = steps (steps s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc,steps,ih,steps]

theorem steps_odd (h : s.x%2=1) (n : ℕ) : (steps s n).x%2=1 := by
  induction n with
  | zero => exact h
  | succ n ih => exact next_odd ih

theorem steps_gcd (h : s.x%2=1) (n : ℕ) :
    Int.gcd (steps s n).x (steps s n).y = Int.gcd s.x s.y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [steps,next_gcd (steps_odd h n),ih]

theorem steps_d (s : State) (n : ℕ) : |(steps s n).d| ≤ |s.d|+2*n := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps]
    exact (next_d _).trans (by omega)

theorem term_le (hx : x%2=1) (hy : y%2≠0) :
    4*|term x y| ≤ |x|+|y| := by
  have h := abs_add_le (sigma x y*x) y
  rw [← divisible hx hy,abs_mul,abs_of_pos (by decide : (0:ℤ) < 4),abs_mul,sigma_abs,one_mul] at h
  exact h

end SU8.CommonDivisor
