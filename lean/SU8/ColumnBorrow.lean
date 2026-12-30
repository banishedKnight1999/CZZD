import SU8.ColumnAdder

/-! The final borrow simultaneously gives a comparison and selects the truncated difference. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
def digit (i j c : Bool) := i ^^ j ^^ c

def borrow (i j c : Bool) := decide (i.toNat < j.toNat+c.toNat)

theorem difference (i j c : Bool) :
    (digit i j c).toNat+j.toNat+c.toNat = i.toNat+2*(borrow i j c).toNat := by
  cases i <;> cases j <;> cases c <;> decide

def subLoop : ℕ → Digits → Digits → Bool → Digits × Bool
  | 0,_,_,c => ([],c)
  | n+1,a,b,c =>
    let i := a.headD false
    let j := b.headD false
    let (r,h) := subLoop n a.tail b.tail (borrow i j c)
    (digit i j c::r,h)

theorem subLoop_length (n : ℕ) (a b : Digits) (c : Bool) :
    (subLoop n a b c).1.length = n := by
  induction n generalizing a b c with
  | zero => rfl
  | succ n ih => simp only [subLoop,List.length_cons,ih]

theorem subLoop_value (ha : a.length ≤ n) (hb : b.length ≤ n) (c : Bool) :
    read (subLoop n a b c).1 + read b + c.toNat =
      read a + 2^n * (subLoop n a b c).2.toNat := by
  induction n generalizing a b c with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : a.length = 0),
      List.length_eq_zero_iff.mp (by omega : b.length = 0)]
    simp [read,subLoop]
  | succ n ih =>
    have step := ih (a:=a.tail) (b:=b.tail) (by rw [List.length_tail];omega)
      (by rw [List.length_tail];omega) (borrow (a.headD false) (b.headD false) c)
    have := difference (a.headD false) (b.headD false) c
    have := view a
    have := view b
    simp only [subLoop,read,pow_succ',mul_assoc]
    omega

def subtract (a b : Digits) :=
  let (d,c) := subLoop (max a.length b.length) a b false
  (if c then [] else store d,c)

theorem subtract_spec (a b : Digits) :
    Holds (read a-read b) (subtract a b).1 ∧
    ((subtract a b).2 = true ↔ read a < read b) := by
  let n := max a.length b.length
  have f : read a < 2^n := (fits a).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have e := subLoop_value (a:=a) (b:=b) (n:=n) (le_max_left _ _) (le_max_right _ _) false
  have v := fits (subLoop n a b false).1
  rw [subLoop_length] at v
  unfold subtract
  generalize subLoop n a b false = r at e v
  rcases r with ⟨z,_|_⟩
  · simp only [Bool.toNat_false,mul_zero] at e
    simp only [Bool.false_eq_true,if_false,false_iff,not_lt,Holds,read_store]
    exact ⟨⟨by omega,canonical _⟩,by omega⟩
  change read z < 2^n at v
  simp only [Bool.toNat_true,Bool.toNat_false,mul_one] at e
  simp only [if_true,true_iff,Holds,read]
  exact ⟨⟨by omega,Or.inl rfl⟩,by omega⟩

end SU8.IndexBits
