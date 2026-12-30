import SU8.WordWires

/-! Ripple addition. A full adder has two three-input truth tables.
The final carry is already available as a wire. -/
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

def low (x y z : Bool) := decide ((x.toNat+y.toNat+z.toNat)%2 = 1)
def high (x y z : Bool) := decide (2 ≤ x.toNat+y.toNat+z.toNat)

theorem unit_bit (x : ℕ) : (x.testBit 0).toNat = x%2 := by
  rw [Nat.testBit_zero]
  by_cases e : x%2 = 1
  · simp [e]
  · simp [e];omega

theorem low_bit (x y : ℕ) (z : Bool) :
    (x+y+z.toNat).testBit 0 = low (x.testBit 0) (y.testBit 0) z := by
  rw [low,unit_bit,unit_bit,Nat.testBit_zero]
  congr 1
  apply propext
  omega

theorem high_bits (x y : ℕ) (z : Bool) :
    (x+y+z.toNat)/2 =
      x/2+y/2+(high (x.testBit 0) (y.testBit 0) z).toNat := by
  rw [high,unit_bit,unit_bit]
  have hz : z.toNat ≤ 1 := by cases z <;> decide
  by_cases e : 2 ≤ x%2+y%2+z.toNat
  · simp [e];omega
  · simp [e];omega

theorem Fits.half (h : Fits (n+1) a) : Fits n (fun x => a x / 2) := by
  intro x
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
  rw [← pow_succ]
  exact h x

theorem cast_word (hc : Has s c) : Word s (fun x => (c x).toNat) := by
  intro i
  cases i with
  | zero =>
    convert hc using 1
    funext x;rw [Bit];cases c x <;> rfl
  | succ i =>
    refine Or.inr ⟨false,?_⟩
    funext x
    rw [Bit,Nat.testBit_succ]
    have e : (c x).toNat/2 = 0 := by cases c x <;> rfl
    rw [e];simp

theorem adc (ha : Word s a) (hb : Word s b) (hc : Has s c)
    (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (10*n) t ∧ Word t (fun x => a x+b x+(c x).toNat) := by
  induction n generalizing s a b c with
  | zero =>
    have h : (fun x => a x+b x+(c x).toNat) = fun x => (c x).toNat := by
      funext x
      have u := fa x;have v := fb x;simp at u v;simp [u,v]
    rw [h,Nat.mul_zero]
    exact ⟨s,.skip _,cast_word hc⟩
  | succ n ih =>
    obtain ⟨u,f,hf⟩ := ternary (ha 0) (hb 0) hc low
    obtain ⟨v,g,hg⟩ := ternary ((ha 0).mono f) ((hb 0).mono f) (hc.mono f) high
    have e := f.seq g
    obtain ⟨t,ht,h⟩ := ih ((ha.div 1).mono e) ((hb.div 1).mono e) hg fa.half fb.half
    refine ⟨t,(e.seq ht).pad (by omega),?_⟩
    intro i
    cases i with
    | zero =>
      convert hf.mono (g.seq ht) using 1
      exact funext (fun x => low_bit (a x) (b x) (c x))
    | succ i =>
      convert h i using 1
      funext x
      rw [Bit,Nat.testBit_succ,high_bits]
      rfl

theorem add (ha : Word s a) (hb : Word s b) (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (10*n) t ∧ Word t (fun x => a x+b x) := by
  simpa using adc ha hb (constant s false) fa fb

end SU8.BitNetwork
