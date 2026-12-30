import SU8.DigitCode

/-! One subtraction program supplies both the truncated difference and the comparison bit. -/
open SU8.Net SU8.Board
namespace SU8.Wiring
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

variable {P : Type} {u : P → Bool} {k n m j : ℕ}
variable {t b d : Buffer P} {p q r : Pin P} {v : Bool} {x y : ℕ}
variable {a f : Line P}
def difference (n : ℕ) (t : Buffer P) (a f : Line P) : Buffer P × Line P × Pin P :=
  let i := invert n t f
  let s := addRows n i.1 a i.2 (.lit true)
  let c := s.2 n
  let d := selectLine n s.1 c (tab n s.2) (blank P)
  (d.1,d.2,c)

theorem difference_eval (ha : Bits u t a x) (hf : Bits u t f y)
    (hx : x < 2^n) (hy : y < 2^n) :
    Goes u t (difference n t a f).1 (14*n) ∧
      Bits u (difference n t a f).1 (difference n t a f).2.1 (x-y) ∧
      At u (difference n t a f).1 (difference n t a f).2.2 (decide (y ≤ x)) := by
  obtain ⟨e,i⟩ := invert_eval hf hy
  obtain ⟨g,s⟩ := addRows_eval (ha.mono e) i (literal _ true) hx (by omega)
  have h := s n
  rw [Bool.toNat_true,BitNetwork.compare_bit hx hy] at h
  obtain ⟨d,z⟩ := selectLine_eval h (s.cut n) (blank_eval _) (cut_bound _ _) (by positivity)
  refine ⟨((e.seq g).seq d).pad (by omega),?_,h.mono d⟩
  rw [Bool.toNat_true] at z
  by_cases c : y ≤ x
  · have l : x+(2^n-(y+1))+1 = x-y + 2^n := by omega
    rw [if_pos (decide_eq_true c),l,cut,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at z
    exact z
  · rw [if_neg (by simp [c])] at z
    rw [Nat.sub_eq_zero_of_le (by omega : x ≤ y)]
    exact z

def plusLine (n : ℕ) (t : Buffer P) (a f : Line P) :=
  addRows n t (tab n a) (tab n f) (.lit false)

theorem plusLine_eval (ha : Bits u t a x) (hf : Bits u t f y) (n : ℕ) :
    Goes u t (plusLine n t a f).1 (10*n) ∧
      Bits u (plusLine n t a f).1 (plusLine n t a f).2 (cut n x + cut n y) :=
  addRows_eval (ha.cut n) (hf.cut n) (literal _ false) (cut_bound _ _) (cut_bound _ _)

def minusLine (n : ℕ) (t : Buffer P) (a f : Line P) :=
  let d := difference n t (tab n a) (tab n f)
  (d.1,d.2.1)

theorem minusLine_eval (ha : Bits u t a x) (hf : Bits u t f y) (n : ℕ) :
    Goes u t (minusLine n t a f).1 (14*n) ∧
      Bits u (minusLine n t a f).1 (minusLine n t a f).2 (cut n x - cut n y) := by
  obtain ⟨e,h,_⟩ := difference_eval (ha.cut n) (hf.cut n) (cut_bound _ _) (cut_bound _ _)
  exact ⟨e,h⟩

def cmpLine (n : ℕ) (t : Buffer P) (a f : Line P) :=
  let d := difference n t (tab n f) (tab n a)
  (d.1,flag d.2.2)

theorem cmpLine_eval (ha : Bits u t a x) (hf : Bits u t f y) (n : ℕ) :
    Goes u t (cmpLine n t a f).1 (14*n) ∧
      Bits u (cmpLine n t a f).1 (cmpLine n t a f).2 (decide (cut n x ≤ cut n y)).toNat := by
  obtain ⟨e,_,h⟩ := difference_eval (hf.cut n) (ha.cut n) (cut_bound _ _) (cut_bound _ _)
  exact ⟨e,flag_eval h⟩

end SU8.Wiring
