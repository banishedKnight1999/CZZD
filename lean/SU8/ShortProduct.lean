import SU8.ResidueCircuit

/-! Base case of the binary transform recursion. Select shifted
copies of the first factor and use ripple addition. -/
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

theorem Fits.mul (fa : Fits n a) (fb : Fits m b) : Fits (n+m) (fun x => a x*b x) := by
  intro x
  rw [pow_add];exact Nat.mul_lt_mul'' (fa x) (fb x)

theorem times_digit (x y : ℕ) :
    x*y = (if y.testBit 0 then x else 0) + 2*(x*(y/2)) := by
  simp only [Nat.testBit_zero,decide_eq_true_eq]
  split
  next h =>
    conv => lhs;arg 2;rw [show y = 1+2*(y/2) by omega]
    ring
  next h =>
    conv => lhs;arg 2;rw [show y = 2*(y/2) by omega]
    ring

theorem simple_product (ha : Word s a) (hb : Word s b) (fa : Fits n a) (fb : Fits m b) :
    ∃ t, Run s (m*(3*n+10*(n+m))) t ∧ Word t (fun x => a x*b x) := by
  induction m generalizing b s with
  | zero =>
    have e : (fun x => a x*b x) = fun _ => 0 := by
      funext x;have h := fb x;simp at h;simp [h]
    rw [e,Nat.zero_mul]
    exact ⟨s,.skip _,number s _⟩
  | succ m ih =>
    have h0 : Fits n (fun _ : I => 0) := fun _ => by dsimp;positivity
    obtain ⟨u,h,e⟩ := select (hb 0) ha (number _ 0) fa h0
    obtain ⟨v,k,g⟩ := ih (ha.mono h) ((hb.div 1).mono h) fb.half
    have hw : Fits (n+(m+1)) (fun x => 2^1*(a x*(b x/2))) := by
      intro x
      dsimp only;rw [← Nat.add_assoc,pow_succ,mul_comm]
      exact Nat.mul_lt_mul_of_pos_right ((fa.mul fb.half) x) (by decide)
    obtain ⟨t,l,q⟩ := add (e.mono k) (g.up 1)
      ((fa.select h0 (Bit b 0)).mono (Nat.le_add_right n (m+1))) hw
    refine ⟨t,((h.seq k).seq l).pad (by nlinarith),?_⟩
    convert q using 1
    exact funext (fun x => times_digit _ _)

theorem short_product (I : Type) (n : ℕ) : Multiplication (I:=I) n (23*n*n) := by
  intro a b s ha hb fa fb
  obtain ⟨t,e,g⟩ := simple_product ha hb fa fb
  exact ⟨t,e.pad (le_of_eq (by ring)),g⟩

end SU8.BitNetwork
