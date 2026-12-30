import SU8.NormalizeDiv
import SU8.FastProduct

/-! Conditional shifts for a common numerator and denominator.
Shift distances above the word width require no gates. -/
open SU8.Division SU8.BitCost
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

theorem Fits.shift (h : Fits n a) (k : ℕ) :
    Fits (n+k) (fun x => a x*2^k) := by
  intro x
  rw [pow_add];exact Nat.mul_lt_mul_of_pos_right (h x) (by positivity)

theorem scaling (k : ℕ) (ha : Word s a) (hb : Word s b)
    (h : ∀ x, Valid n (a x) (b x)) :
    ∃ t, Run s (60*n) t ∧ Word t (fun x => (scale n k (a x) (b x)).1) ∧
        Word t (fun x => (scale n k (a x) (b x)).2) := by
  by_cases hk : 2^k < n
  · have fa : Fits (n+n) a := fun x => (h x).bound
    have fb : Fits n b := fun x => (h x).upper
    have f : Fits (3*n) (fun _ : I => 2^n-1) := by
      refine Fits.mono (n:=n) ?_ (by omega)
      intro _
      have : 0 < (2:ℕ)^n := by positivity
      dsimp only;omega
    have pa := (fa.shift (2^k)).mono (show n+n+2^k ≤ 3*n by omega)
    have pb := (fb.shift (2^k)).mono (show n+2^k ≤ 3*n by omega)
    obtain ⟨u,e,d⟩ := le (hb.shift _) (number _ _) pb f
    obtain ⟨v,g,l⟩ := select d ((ha.shift _).mono e) (ha.mono e) pa (fa.mono (by omega))
    obtain ⟨t,k₁,r⟩ := select (d.mono g) ((hb.shift _).mono (e.seq g)) (hb.mono (e.seq g))
      pb (fb.mono (by omega))
    have aux (x : I) : b x*2^(2^k) ≤ 2^n-1 ↔ b x*2^(2^k) < 2^n := by
      have : 0 < (2:ℕ)^n := by positivity
      omega
    refine ⟨t,((e.seq g).seq k₁).pad (by omega),?_,?_⟩
    · convert l.mono k₁ using 1
      funext x;simp only [scale,decide_eq_true_eq,aux];split <;> rfl
    · convert r using 1
      funext x;simp only [scale,decide_eq_true_eq,aux];split <;> rfl
  · have e (x : I) : ¬b x*2^(2^k) < 2^n :=
      not_lt.mpr ((Nat.pow_le_pow_right (by decide) (le_of_not_gt hk)).trans
        (Nat.le_mul_of_pos_left _ (h x).pos))
    refine ⟨s,(Run.skip s).pad (Nat.zero_le _),?_,?_⟩
    · simpa only [scale,e,if_false] using ha
    · simpa only [scale,e,if_false] using hb

theorem normalizer (k : ℕ) (ha : Word s a) (hb : Word s b)
    (h : ∀ x, Valid n (a x) (b x)) :
    ∃ t, Run s (k*(60*n)) t ∧ Word t (fun x => (normalize n k (a x) (b x)).1) ∧
        Word t (fun x => (normalize n k (a x) (b x)).2) := by
  induction k generalizing a b s with
  | zero => rw [Nat.zero_mul];exact ⟨s,.skip _,ha,hb⟩
  | succ k ih =>
    obtain ⟨u,e,l,r⟩ := scaling k ha hb h
    obtain ⟨t,g,f,p⟩ := ih l r (fun x => ((h x).step k).1)
    rw [Nat.succ_mul,Nat.add_comm]
    exact ⟨t,e.seq g,f,p⟩

end SU8.BitNetwork
