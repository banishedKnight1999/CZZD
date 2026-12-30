import SU8.BitNetwork

/-! Slicing and fixed shifts only route existing wires. A selector
requires three gates per output bit. -/
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

theorem Word.div (ha : Word s a) (k : ℕ) : Word s (fun x => a x / 2^k) := by
  intro i
  convert ha (i+k) using 1
  exact funext (fun x => Nat.testBit_div_two_pow (n:=k) (a x) i)

theorem Word.mod (ha : Word s a) (k : ℕ) : Word s (fun x => a x % 2^k) := by
  intro i
  by_cases h : i < k
  · convert ha i using 1
    funext x;simp [Bit,Nat.testBit_mod_two_pow,h]
  · refine Or.inr ⟨false,?_⟩
    funext x;simp [Bit,Nat.testBit_mod_two_pow,h]

theorem Word.up (ha : Word s a) (k : ℕ) : Word s (fun x => 2^k*a x) := by
  intro i
  by_cases h : i ≥ k
  · convert ha (i-k) using 1
    funext x;simp [Bit,Nat.testBit_two_pow_mul,h]
  · refine Or.inr ⟨false,?_⟩
    funext x;simp [Bit,Nat.testBit_two_pow_mul,h]

theorem Word.shift (ha : Word s a) (k : ℕ) : Word s (fun x => a x*2^k) := by
  simpa only [mul_comm] using ha.up k

theorem Fits.mono (h : Fits n a) (e : n ≤ m) : Fits m a :=
  fun x => (h x).trans_le (Nat.pow_le_pow_right (by decide) e)

theorem Fits.high (h : Fits n a) {i : ℕ} (e : n ≤ i) (s : Bank I) :
    Has s (Bit a i) := by
  refine Or.inr ⟨false,?_⟩
  funext x
  rw [Bit,show i = 0+i from (Nat.zero_add i).symm,Nat.testBit_add,
    Nat.div_eq_of_lt (h.mono e x)]
  rfl

theorem Fits.select (ha : Fits n a) (hb : Fits n b) (c : Wire I) :
    Fits n (fun x => if c x then a x else b x) := by
  intro x;dsimp only;split;exact ha x;exact hb x

theorem select (hc : Has s c) (ha : Word s a) (hb : Word s b)
    (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (n*3) t ∧ Word t (fun x => if c x then a x else b x) := by
  let f := fun x => if c x then a x else b x
  let P (u : Bank I) (j : ℕ) := ∀ i, i < j → Has u (Bit f i)
  have he : ∃ t, Run s (n*3) t ∧ P t n := by
    apply repeat_bank
    · intro i hi;omega
    intro t j _ e h
    obtain ⟨u,g,k⟩ := multiplexer (hc.mono e) ((ha j).mono e) ((hb j).mono e)
    refine ⟨u,g,?_⟩
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · convert k using 1
      funext x
      simp only [Bit,f];split <;> rfl
    · exact (h i lt).mono g
  obtain ⟨t,e,h⟩ := he
  exact ⟨t,e,fun i => if hi : i < n then h i hi else (fa.select fb c).high (le_of_not_gt hi) t⟩

theorem ternary {u v : Wire I} (hu : Has s u) (hv : Has s v) (hc : Has s c)
    (g : Bool → Bool → Bool → Bool) :
    ∃ t, Run s 5 t ∧ Has t (fun x => g (u x) (v x) (c x)) := by
  obtain ⟨a,ha,p⟩ := gate hu hv (fun y z => g y z true)
  obtain ⟨b,hb,q⟩ := gate (hu.mono ha) (hv.mono ha) (fun y z => g y z false)
  obtain ⟨t,ht,r⟩ := multiplexer (hc.mono (ha.seq hb)) (p.mono hb) q
  refine ⟨t,(ha.seq hb).seq ht,?_⟩
  convert r using 1
  funext x
  cases c x <;> rfl

end SU8.BitNetwork
