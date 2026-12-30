import SU8.BitAdder

/-! Complementing the subtrahend and adding one yields both the
truncated difference and the comparison bit. -/
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

def inv (n : ℕ) (a : I → ℕ) := fun x => 2^n-(a x+1)

theorem Fits.inv (fa : Fits n a) : Fits n (BitNetwork.inv n a) := by
  intro x
  rw [BitNetwork.inv]
  have := fa x
  omega

theorem invert (ha : Word s a) (fa : Fits n a) :
    ∃ t, Run s n t ∧ Word t (inv n a) := by
  let P (t : Bank I) (j : ℕ) := ∀ i, i < j → Has t (Bit (inv n a) i)
  have h : ∃ t, Run s (n*1) t ∧ P t n := by
    apply repeat_bank
    · intro i hi;omega
    intro t j hj e u
    obtain ⟨v,hv,w⟩ := gate ((ha j).mono e) (constant t false) (fun x _ => !x)
    refine ⟨v,hv,?_⟩
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · convert w using 1
      funext x
      simp [Bit,inv,Nat.testBit_two_pow_sub_succ (fa x),hj]
    · exact (u _ lt).mono hv
  rw [Nat.mul_one] at h
  obtain ⟨t,e,v⟩ := h
  exact ⟨t,e,fun i => if hi : i < n then v _ hi else fa.inv.high (le_of_not_gt hi) t⟩

theorem compare_bit {x y n : ℕ} (hx : x < 2^n) (hy : y < 2^n) :
    (x+(2^n-(y+1))+1).testBit n = decide (y ≤ x) := by
  rw [Nat.testBit_to_div_mod]
  by_cases h : y ≤ x
  · have e : x+(2^n-(y+1))+1 = x-y + 2^n := by omega
    have l : x-y < 2^n := by omega
    rw [e,Nat.add_div_right _ (by positivity),Nat.div_eq_of_lt l]
    simp [h]
  · rw [Nat.div_eq_of_lt (show x+(2^n-(y+1))+1 < 2^n by omega)]
    simp [h]

theorem subtract (ha : Word s a) (hb : Word s b) (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (14*n) t ∧ Word t (fun x => a x-b x) ∧
      Has t (fun x => decide (b x ≤ a x)) := by
  obtain ⟨u,hu,e⟩ := invert hb fb
  obtain ⟨v,hv,f⟩ := adc (ha.mono hu) e (constant u true) fa fb.inv
  let F := fun x => a x+(2^n-(b x+1))+1
  change Word v F at f
  have h : Has v (fun x => decide (b x ≤ a x)) := by
    convert f n using 1
    exact funext (fun x => (compare_bit (fa x) (fb x)).symm)
  have hf : Fits n (fun x => F x%2^n) := fun _ => Nat.mod_lt _ (by positivity)
  have hg : Fits n (fun _ : I => 0) := fun _ => by dsimp;positivity
  obtain ⟨t,ht,g⟩ := select h (f.mod n) (number v 0) hf hg
  refine ⟨t,((hu.seq hv).seq ht).pad (by omega),?_,h.mono ht⟩
  convert g using 1
  funext x
  have l := fa x
  have k := fb x
  by_cases b₀ : b x ≤ a x
  · have u : F x = a x-b x + 2^n := by unfold F;omega
    rw [if_pos (decide_eq_true b₀),u,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg (by simp [b₀])]
    omega

theorem le (ha : Word s a) (hb : Word s b) (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (14*n) t ∧ Has t (fun x => decide (a x ≤ b x)) := by
  obtain ⟨t,e,_,h⟩ := subtract hb ha fb fa
  exact ⟨t,e,h⟩

end SU8.BitNetwork
