import SU8.DivisorDot

/-! Remove a common power of two when both low windows vanish, and keep its value in
a third register. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def common (m : ℕ) : Sheet :=
  leq (m+1) (add m (grab m 0) (grab m 1)) (const 1 0)

def shiftBoth (n w m : ℕ) : Sheet :=
  triple (mux n (common m) (extract n 0 m) (grab n 0))
    (mux n (common m) (extract n 1 m) (grab n 1))
    (mux w (common m) (left w m (grab w 2)) (grab w 2))

theorem common_eval (t : Bus) (m : ℕ) :
    (val (common m) t).testBit 0 = true ↔ 2^m ∣ t 0 ∧ 2^m ∣ t 1 := by
  have a : cut m (t 0)+cut m (t 1) < 2^(m+1) := by
    rw [pow_succ]
    have := cut_lt m (t 0)
    have := cut_lt m (t 1)
    omega
  rw [common,val_leq,val_add,val_grab,val_grab,cut_cut,cut_cut,cut_eq a,val_const,
    cut_zero,cut_zero,bit0,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero,
    Nat.dvd_iff_mod_eq_zero,cut,cut]
  omega

theorem shift_skip (a : t 0 < 2^n) (b : t 1 < 2^n) (c : t 2 < 2^w)
    (e : ¬(2^m ∣ t 0 ∧ 2^m ∣ t 1)) :
    let u := (shiftBoth n w m).run t
    u 0 = t 0 ∧ u 1 = t 1 ∧ u 2 = t 2 := by
  obtain ⟨j,l,h⟩ := three_out t (mux n (common m) (extract n 0 m) (grab n 0))
    (mux n (common m) (extract n 1 m) (grab n 1))
    (mux w (common m) (left w m (grab w 2)) (grab w 2))
  have p := mt (common_eval t m).mp e
  simp only [shiftBoth,j,l,h,val_mux,if_neg p,val_grab,cut_eq a,cut_eq b,cut_eq c,
    and_self]

theorem shift_take (a : t 0 < 2^n) (b : t 1 < 2^n) (c : t 2 = 2^k)
    (d : k+m < w) (e : 2^m ∣ t 0 ∧ 2^m ∣ t 1) :
    let u := (shiftBoth n w m).run t
    u 0 = t 0 / 2^m ∧ u 1 = t 1 / 2^m ∧ u 2 = 2^(k+m) := by
  obtain ⟨j,l,h⟩ := three_out t (mux n (common m) (extract n 0 m) (grab n 0))
    (mux n (common m) (extract n 1 m) (grab n 1))
    (mux w (common m) (left w m (grab w 2)) (grab w 2))
  have p := (common_eval t m).mpr e
  have g := Nat.pow_lt_pow_right (by decide : 1<2) d
  have f := Nat.pow_lt_pow_right (by decide : 1<2) (show k<w by omega)
  have s : (2:ℕ)^m*2^k = 2^(k+m) := by rw [pow_add,mul_comm]
  simp only [shiftBoth,j,l,h,val_mux,if_pos p,val_extract,val_left,val_grab,cut_cut,c,
    cut_eq f,s,cut_eq g,cut_eq ((Nat.div_le_self _ _).trans_lt a),
    cut_eq ((Nat.div_le_self _ _).trans_lt b),and_self]

theorem shift_fee (h : m ≤ w) (e : n ≤ w) :
    (shiftBoth n w m).fee ≤ 600*(w+1) := by
  simp [shiftBoth,triple,common]
  omega

end SU8.CommonDivisor
