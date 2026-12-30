import SU8.DivisorShift

/-! Descending powers of two find the exact common shift with one linear scan per
binary digit of the width. -/
namespace SU8.CommonDivisor
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {d x y z : ℤ} {k m n r : ℕ}
open SU8.Board
variable {i j h w : ℕ} {t : Bus} {s : State} {M N : Block}
def measure (t : Bus) := t 2 * Nat.gcd (t 0) (t 1)

structure Limited (n w m : ℕ) (t : Bus) : Prop where
  x : t 0 < 2^n
  y : t 1 < 2^n
  scale : ∃ k : ℕ, t 2 = 2^k ∧ k+m ≤ w
  active : ¬(2^m ∣ t 0 ∧ 2^m ∣ t 1)

theorem divide_limit {a : ℕ} (e : 2^m ∣ a) (f : 2^m ∣ (a / 2^m)) :
    2^(m+m) ∣ a := by
  rw [pow_add]
  exact (mul_dvd_mul_left _ f).trans (dvd_of_eq (Nat.mul_div_cancel' e))

theorem halved (p : 0 < m) (u : Limited n w (m+m) t) :
    let v := (shiftBoth n w m).run t
    Limited n w m v ∧ measure v = measure t := by
  obtain ⟨k,h,c⟩ := u.scale
  by_cases a : 2^m ∣ t 0 ∧ 2^m ∣ t 1
  · obtain ⟨i,j,l⟩ := shift_take u.x u.y h (by omega : k+m < w) a
    refine ⟨⟨i.trans_lt ((Nat.div_le_self _ _).trans_lt u.x),
      j.trans_lt ((Nat.div_le_self _ _).trans_lt u.y),⟨k+m,l,by omega⟩,?_⟩,?_⟩
    · rw [i,j]
      exact fun b => u.active ⟨divide_limit a.1 b.1,divide_limit a.2 b.2⟩
    · unfold measure
      rw [i,j,l,h,pow_add,mul_assoc,← Nat.gcd_mul_left,
        Nat.mul_div_cancel' a.1,Nat.mul_div_cancel' a.2]
  · have g : t 2 < 2^w := h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    obtain ⟨i,j,l⟩ := shift_skip u.x u.y g a
    refine ⟨⟨i.trans_lt u.x,j.trans_lt u.y,⟨k,l.trans h,by omega⟩,?_⟩,?_⟩
    · rw [i,j];exact a
    · unfold measure;rw [i,j,l]

def strip (n w : ℕ) : ℕ → Sheet
  | 0 => triple (grab n 0) (grab n 1) (grab w 2)
  | r+1 => .pipe (shiftBoth n w (2^r)) (strip n w r)

theorem strip_eval (a : Limited n w (2^r) t) :
    let v := (strip n w r).run t
    Limited n w 1 v ∧ measure v = measure t := by
  induction r generalizing t with
  | zero =>
    rw [pow_zero] at a
    obtain ⟨i,j,l⟩ := three_out t (grab n 0) (grab n 1) (grab w 2)
    obtain ⟨k,h,c⟩ := a.scale
    have g : t 2 < 2^w := h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [val_grab,cut_eq a.x] at i
    rw [val_grab,cut_eq a.y] at j
    rw [val_grab,cut_eq g] at l
    rw [strip]
    refine ⟨⟨i.trans_lt a.x,j.trans_lt a.y,⟨k,l.trans h,c⟩,?_⟩,?_⟩
    · rw [i,j];exact a.active
    · unfold measure;rw [i,j,l]
  | succ r ih =>
    rw [pow_succ,mul_two] at a
    obtain ⟨u,v⟩ := halved (by positivity) a
    obtain ⟨l,g⟩ := ih u
    rw [strip,Sheet.run];exact ⟨l,g.trans v⟩

theorem strip_fee (c : 2^r ≤ w) (h : n ≤ w) :
    (strip n w r).fee ≤ (r+1)*(700*(w+1)) := by
  induction r with
  | zero => simp [strip,triple];omega
  | succ r ih =>
    rw [pow_succ] at c
    have e : 2^r ≤ w := by omega
    have a := ih e
    have b := shift_fee e h
    rw [strip,fee_pipe,Nat.succ_mul]
    omega

end SU8.CommonDivisor
