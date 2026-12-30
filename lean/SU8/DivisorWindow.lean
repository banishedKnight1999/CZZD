import SU8.DivisorDot

/-! A block reads only as many low bits as it will discard. The counter uses a fixed
bias for every subblock. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def bias (h : ℕ) (d : ℤ) : ℕ := (d+2^h).toNat

def Enough (h w : ℕ) (s : State) := |s.d|+(w:ℤ) < 2^h

structure Entry (h w : ℕ) (t : Bus) (s : State) : Prop where
  count : t 0 = bias h s.d
  lhs : cut w (t 1) = bits w s.x
  rhs : cut w (t 2) = bits w s.y

structure Returned (h w : ℕ) (t : Bus) (d : ℤ) (M : Block) : Prop where
  count : t 0 = bias h d
  a : t 1 = bits (w+2) M.a
  b : t 2 = bits (w+2) M.b
  c : t 3 = bits (w+2) M.c
  d₁ : t 4 = bits (w+2) M.d

def Programmed (h r : ℕ) (a : Sheet) :=
  ∀ t s, s.x%2 = 1 → Enough h (size r) s → Entry h (size r) t s →
    Returned h (size r) (a.run t) (steps s (2^r)).d (block r s)

theorem Enough.clock (e : Enough h w s) : |s.d| < 2^h := by unfold Enough at e;omega

theorem bias_spec (e : |d| < 2^h) :
    (bias h d : ℤ) = d+2^h ∧ bias h d < 2^(h+1) := by
  obtain ⟨u,v⟩ := abs_lt.mp e
  have j : (bias h d : ℤ) = d+2^h := Int.toNat_of_nonneg (by omega)
  exact ⟨j,by exact_mod_cast (show (bias h d : ℤ) < 2^(h+1) by rw [j,pow_succ];omega)⟩

theorem bias_pos (e : |d| < 2^h) : 2^h+1 ≤ bias h d ↔ 0 < d := by
  have p := (bias_spec e).1
  have t : ((2^h:ℕ):ℤ) = 2^h := by push_cast;rfl
  omega

theorem Enough.first (e : Enough h (size (r+1)) s) : Enough h (size r) s := by
  unfold Enough at *
  rw [size_next] at e;omega

theorem Enough.second (e : Enough h (size (r+1)) s) :
    Enough h (size r) (steps s (2^r)) := by
  unfold Enough at *
  rw [size_next] at e
  have f := steps_d s (2^r)
  unfold size at *
  push_cast at *
  omega

theorem trim (e : m ≤ n) (x : ℕ) : cut m (cut n x) = cut m x :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow _ e)

theorem Entry.trimmed (a : Entry h n t s) (e : m ≤ n) : Entry h m t s := by
  refine ⟨a.count,?_,?_⟩
  · rw [← trim e,a.lhs,bits_shrink e]
  · rw [← trim e,a.rhs,bits_shrink e]

theorem Describes.limits (g : Describes M s (2^r)) :
    |M.a| < 2^(size r+1) ∧ |M.b| < 2^(size r+1) ∧
    |M.c| < 2^(size r+1) ∧ |M.d| < 2^(size r+1) := by
  have u := g.top
  have v := g.bot
  rw [denom] at u v
  have := abs_nonneg M.a
  have := abs_nonneg M.b
  have := abs_nonneg M.c
  have := abs_nonneg M.d
  have j : 0 < (2:ℤ)^size r := by positivity
  rw [pow_succ]
  omega

end SU8.CommonDivisor
