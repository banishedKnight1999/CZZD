import SU8.SheetProduct

/-! The normalization pass makes one conditional shift for each possible bit of the
shift distance. Distances exceeding the register size need no shift instruction. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.Division
open SU8.BitNetwork (Quasi)
variable {x : Bus} {a b c : ℕ}
def readPair (x : Bus) := (x 0,x 1)

@[simp] theorem read_pair (p q : Sheet) (x : Bus) :
    readPair ((pair p q).run x) = (val p x,val q x) := by
  simp [readPair]

def resize (n d i : ℕ) := left (2*n) d (grab (2*n) i)

def moving (n d i : ℕ) : Sheet :=
  let w := 4*n
  let t := leq w (const w (2^n)) (resize n d 1)
  mux w t (grab w i) (resize n d i)

def slide (n k : ℕ) : Sheet :=
  if 2^k < n then pair (moving n (2^k) 0) (moving n (2^k) 1)
  else pair (grab (2*n) 0) (grab (2*n) 1)

theorem up_value (p : x j < 2^(2*n)) (d : ℕ) :
    val (resize n d j) x = x j*2^d := by
  rw [resize,val_left,val_grab,cut_cut,cut_eq p,mul_comm]

theorem moving_eval (v : Valid n (x 0) (x 1)) (h : x j < 2^(2*n)) (d : m < n) :
    val (moving n m j) x = if x 1*2^m < 2^n then x j*2^m else x j := by
  have t := v.upper
  have u := t.trans_le (Nat.pow_le_pow_right (by decide) (show n ≤ 2*n by omega))
  have p := Nat.pow_lt_pow_right (by decide : 1 < 2) (show n < 4*n by omega)
  have a := (prod_lt (a:=x 1) (b:=2^m) t
    (Nat.pow_lt_pow_right (by decide) d)).trans_le
    (Nat.pow_le_pow_right (by decide) (show n+n ≤ 4*n by omega))
  have b := (prod_lt h (Nat.pow_lt_pow_right (by decide : 1 < 2) d)).trans_le
    (Nat.pow_le_pow_right (by decide) (show 2*n+n ≤ 4*n by omega))
  simp only [moving,val_mux,val_leq,val_grab,val_const,up_value h,up_value u,
    cut_cut,cut_eq p,cut_eq a,cut_eq b,cut_mono h (show 2*n ≤ 4*n by omega),
    bit0,decide_eq_true_eq]
  split <;> split <;> omega

theorem slide_eval (v : Valid n (x 0) (x 1)) (k : ℕ) :
    readPair ((slide n k).run x) = scale n k (x 0) (x 1) := by
  have u : x 0 < 2^(2*n) := by rw [two_mul];exact v.bound
  have w := v.upper.trans_le (Nat.pow_le_pow_right (by decide) (show n ≤ 2*n by omega))
  rw [slide]
  split
  next d =>
    rw [read_pair,moving_eval v u d,moving_eval v w d,scale]
    split <;> rfl
  next d =>
    have q : 2^n ≤ x 1*2^(2^k) :=
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt d)).trans (Nat.le_mul_of_pos_left _ v.pos)
    simp [scale,not_lt.mpr q,cut_eq u,cut_eq w]

theorem slide_fee (n k : ℕ) : (slide n k).fee ≤ 400*(n+1) := by
  rw [slide];split <;> simp [moving,resize] <;> omega

end SU8.Board
