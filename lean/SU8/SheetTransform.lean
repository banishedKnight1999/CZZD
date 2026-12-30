import SU8.WordButterfly

/-! An executable transform on an array of residues. Both recursive calls are shared
by every output at the next level. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
def stride (n k d : ℕ) := many (2^k) (fun i => grab (n+1) (2*i+d))

def radix (n : ℕ) : ℕ → ℕ → Sheet
  | 0,_ => grab (n+1) 0
  | k+1,r =>
    let smaller := radix n k (r*2)
    .pipe (.cat (2^k) (.pipe (stride n k 0) smaller) (.pipe (stride n k 1) smaller))
      (many (2^(k+1)) (combine n k r))

theorem cat_first {a b : Sheet} (h : j < k) :
    (Sheet.cat k a b).run x j = a.run x j := by
  rw [Sheet.run,merge,if_pos h]

theorem cat_second {a b : Sheet} :
    (Sheet.cat k a b).run x (k+j) = b.run x j := by
  simp [Sheet.run,merge]

theorem strides {a : ℕ → Word n} (h : ArrayOf x (2^(k+1)) a) (d : ℕ) (hd : d ≤ 1) :
    ArrayOf ((stride n k d).run x) (2^k) (fun i => a (2*i+d)) := by
  intro i hi
  have t : 2*i+d < 2^(k+1) := by rw [pow_succ];omega
  rw [stride,many_apply _ _ hi,val_grab,h _ t,cut_eq (spare (small _))]

theorem radix_eval (hn : 0 < n) (k r : ℕ) {a : ℕ → Word n}
    (h : ArrayOf x (2^k) a) :
    ArrayOf ((radix n k r).run x) (2^k) (fft k (2^r) a) := by
  induction k generalizing r a x with
  | zero =>
    intro i hi
    have e : i = 0 := by simpa using hi
    subst i
    rw [radix,fft]
    change val (grab _ _) x = _
    rw [val_grab,h 0 hi,cut_eq (spare (small _))]
  | succ k ih =>
    have p := ih (r*2) (strides h 0 (by decide))
    have q := ih (r*2) (strides h 1 le_rfl)
    have e : (2:Word n)^(r*2) = (2^r)^2 := pow_mul _ _ _
    rw [e] at p q
    intro i hi
    rw [radix,Sheet.run,many_apply _ _ hi,fft]
    apply combine_eval hn _ _ _ hi
    · intro j hj
      rw [cat_first hj,Sheet.run]
      exact p _ hj
    intro j hj
    change (Sheet.cat _ _ _).run x (2^k+j) = _
    rw [cat_second,Sheet.run]
    exact q _ hj

end SU8.Board
