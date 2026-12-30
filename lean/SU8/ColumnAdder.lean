import SU8.NaturalLength

/-! A pass from low to high bits with a single carry implements index addition. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
open SU8.BitNetwork (low high)

theorem full_sum (i j c : Bool) :
    (low i j c).toNat + 2*(high i j c).toNat = i.toNat+j.toNat+c.toNat := by
  cases i <;> cases j <;> cases c <;> decide

def addLoop : ℕ → Digits → Digits → Bool → Digits
  | 0,_,_,c => [c]
  | n+1,a,b,c =>
    let i := a.headD false
    let j := b.headD false
    low i j c :: addLoop n a.tail b.tail (high i j c)

theorem addLoop_length (n : ℕ) (a b : Digits) (c : Bool) :
    (addLoop n a b c).length = n+1 := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih => rw [addLoop,List.length_cons,ih]

theorem addLoop_value (ha : a.length ≤ n) (hb : b.length ≤ n) (c : Bool) :
    read (addLoop n a b c) = read a + read b + c.toNat := by
  induction n generalizing a b c with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : a.length = 0),
      List.length_eq_zero_iff.mp (by omega : b.length = 0)]
    simp [read,addLoop]
  | succ n ih =>
    rw [addLoop,read,ih (by rw [List.length_tail];omega) (by rw [List.length_tail];omega)]
    have := full_sum (a.headD false) (b.headD false) c
    have := view a
    have := view b
    omega

def add (a b : Digits) := store (addLoop (max a.length b.length) a b false)

theorem add_value (a b : Digits) : read (add a b) = read a + read b := by
  rw [add,read_store,addLoop_value (le_max_left _ _) (le_max_right _ _)]
  rfl

theorem add_size (a b : Digits) : (add a b).length ≤ max a.length b.length + 1 :=
  (store_short _).trans_eq (addLoop_length _ _ _ _)

end SU8.IndexBits
