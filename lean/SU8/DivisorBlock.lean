import SU8.DivisorFinish

/-! A block of m updates is represented by a two-by-two integer matrix divided by
4^m. The row norms control every intermediate coefficient. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
structure Block where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def simple (s : State) : Block :=
  if s.y%2=0 then ⟨4,0,0,2⟩ else if 0 < s.d then ⟨0,4,sigma s.x s.y,1⟩
  else ⟨4,0,sigma s.x s.y,1⟩

def Block.topValue (M : Block) (s : State) := M.a*s.x + M.b*s.y
def Block.bottomValue (M : Block) (s : State) := M.c*s.x + M.d*s.y

def join (M N : Block) : Block :=
  ⟨M.a*N.a+M.b*N.c, M.a*N.b+M.b*N.d, M.c*N.a+M.d*N.c, M.c*N.b+M.d*N.d⟩

structure Describes (M : Block) (s : State) (m : ℕ) : Prop where
  fst : M.topValue s = 4^m * (steps s m).x
  snd : M.bottomValue s = 4^m * (steps s m).y
  top : |M.a|+|M.b| ≤ 4^m
  bot : |M.c|+|M.d| ≤ 4^m

variable {s : State} {M N : Block}

theorem simple_ok (h : s.x%2=1) : Describes (simple s) s 1 := by
  by_cases b : s.y%2=0
  · constructor <;> simp [Block.topValue,Block.bottomValue,simple,steps,next,b]
    omega
  have t := divisible h b
  by_cases a : 0 < s.d
  · constructor <;> simp [Block.topValue,Block.bottomValue,simple,steps,next,b,a,sigma_abs,term,t]
  · constructor <;> simp [Block.topValue,Block.bottomValue,simple,steps,next,b,a,sigma_abs,term,t]

theorem Describes.row_bound (h : Describes N s m) (e : |x|+|y| ≤ (4:ℤ)^n) :
    |x*N.a+y*N.c| + |x*N.b+y*N.d| ≤ 4^(m+n) := by
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  simp only [abs_mul]
  calc
    _ = (|N.a|+|N.b|)*|x| + (|N.c|+|N.d|)*|y| := by ring
    _ ≤ (4:ℤ)^m*|x| + 4^m*|y| := add_le_add
      (mul_le_mul_of_nonneg_right h.top (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h.bot (abs_nonneg _))
    _ ≤ _ := by rw [← mul_add,pow_add];exact mul_le_mul_of_nonneg_left e (by positivity)

theorem Describes.concat (h : Describes N s m) (g : Describes M (steps s m) n) :
    Describes (join M N) s (m+n) := by
  refine ⟨?_,?_,h.row_bound g.top,h.row_bound g.bot⟩
  · rw [steps_add,pow_add,mul_assoc,← g.fst]
    calc
      _ = M.a * N.topValue s + M.b * N.bottomValue s := by unfold join Block.topValue Block.bottomValue;dsimp;ring
      _ = _ := by rw [h.fst,h.snd,Block.topValue];ring
  · rw [steps_add,pow_add,mul_assoc,← g.snd]
    calc
      _ = M.c * N.topValue s + M.d * N.bottomValue s := by unfold join Block.topValue Block.bottomValue;dsimp;ring
      _ = _ := by rw [h.fst,h.snd,Block.bottomValue];ring

def block : ℕ → State → Block
  | 0,s => simple s
  | r+1,s => join (block r (steps s (2^r))) (block r s)

theorem block_ok (h : s.x%2=1) (r : ℕ) : Describes (block r s) s (2^r) := by
  induction r generalizing s with
  | zero => exact simple_ok h
  | succ r ih =>
    rw [block,pow_succ,mul_two]
    exact (ih h).concat (ih (steps_odd h _))

end SU8.CommonDivisor
