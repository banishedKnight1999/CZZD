import SU8.SignedWindow

/-! Sign extension and absolute value. The coefficient bounds leave one unused sign
value in every row. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
def negative (m : ℕ) (i : ℕ) : Sheet :=
  leq (m+1) (const (m+1) (2^m)) (grab (m+1) i)

def widen (m n i : ℕ) : Sheet :=
  let v := grab (m+1) i
  mux n (negative m i) (add n v (const n (2^n-2^(m+1)))) v

def absWord (m i : ℕ) : Sheet :=
  let v := grab (m+1) i
  mux (m+1) (negative m i) (sub (m+2) (const (m+2) (2^(m+1))) v) v

theorem one_more (k : ℕ) : (2:ℕ)^k < 2^(k+1) :=
  Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

variable {t : Bus} {i : ℕ}

theorem negative_eval (h : t i = bits (m+1) x) :
    (val (negative m i) t).testBit 0 = decide (2^m ≤ bits (m+1) x) := by
  rw [negative,val_leq,val_const,val_grab,cut_cut,cut_cut,cut_eq (one_more m),h,
    cut_eq (bits_lt _ _),bit0]

theorem bits_lo (l : |x| < 2^m) (h : 0 ≤ x) :
    (bits (m+1) x:ℤ) = x ∧ bits (m+1) x < 2^m := by
  have r : x < 2^m := (abs_lt.mp l).2
  have w := bits_nonneg h (r.trans_le (pow_le_pow_right₀ (by decide) (Nat.le_succ _)))
  exact ⟨w,by exact_mod_cast (w.trans_lt r)⟩

theorem bits_hi (l : |x| < 2^m) (h : x < 0) :
    (bits (m+1) x:ℤ) = x+2^(m+1) ∧ 2^m ≤ bits (m+1) x := by
  have r := (abs_lt.mp l).1
  have w := bits_neg (n:=m+1) (by rw [pow_succ];omega) h
  refine ⟨w,?_⟩
  have g : (2:ℤ)^m ≤ bits (m+1) x := by rw [w,pow_succ];omega
  exact_mod_cast g

theorem widen_eval (h : t i = bits (m+1) x) (l : |x| < 2^m) (b : m+1 ≤ n) :
    val (widen m n i) t = bits n x := by
  have u := Nat.pow_le_pow_right (by decide : 0<2) b
  have f := (bits_lt (m+1) x).trans_le u
  have p : 2^n-2^(m+1) < (2:ℕ)^n := Nat.sub_lt (by positivity) (by positivity)
  rw [widen,val_mux,negative_eval h,val_add,val_grab,h,cut_eq (bits_lt _ _),
    cut_eq f,val_const,cut_cut,cut_eq p]
  by_cases hx : x < 0
  · obtain ⟨w,g⟩ := bits_hi l hx
    rw [if_pos (decide_eq_true g),cut_eq (by have := bits_lt (m+1) x;omega)]
    have r : (2:ℤ)^(m+1) ≤ 2^n := by exact_mod_cast u
    have xx : -(2^n) ≤ x := by
      have v : 0 ≤ (bits (m+1) x : ℤ) := by omega
      omega
    apply Int.natCast_inj.mp
    rw [Nat.cast_add,Int.natCast_sub u,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,w,
      bits_neg xx hx]
    ring
  obtain ⟨w,g⟩ := bits_lo l (le_of_not_gt hx)
  rw [if_neg (by simp [not_le.mpr g])]
  apply Int.natCast_inj.mp
  rw [bits_nonneg (not_lt.mp hx) (n:=n) (by rw [← w];exact_mod_cast f),w]

theorem absWord_eval (h : t i = bits (m+1) x) (l : |x| < 2^m) :
    val (absWord m i) t = x.natAbs := by
  have f := (bits_lt (m+1) x).trans (one_more (m+1))
  rw [absWord,val_mux,negative_eval h,val_sub,val_const,cut_cut,cut_eq (one_more (m+1)),
    val_grab,h,cut_eq (bits_lt _ _),cut_eq f,cut_eq (bits_lt _ _)]
  by_cases hx : x < 0
  · obtain ⟨w,g⟩ := bits_hi l hx
    have e : 2^(m+1)-bits (m+1) x = x.natAbs := by
      have p : ((2^(m+1):ℕ):ℤ) = 2^(m+1) := by push_cast;rfl
      omega
    have u : x.natAbs < 2^m := by exact_mod_cast (show (x.natAbs:ℤ) < 2^m by simpa using l)
    rw [if_pos (decide_eq_true g),e,cut_eq (u.trans (one_more _))]
  obtain ⟨w,g⟩ := bits_lo l (le_of_not_gt hx)
  rw [if_neg (by simp [not_le.mpr g])]
  omega

end SU8.CommonDivisor
