import SU8.BitResidue

/-! Shift-only twiddle factors and the one recursive product of
each frequency pair. -/
open SU8.BinaryTransform
namespace SU8.BitNetwork
set_option maxHeartbeats 1000000

abbrev Mod (b : ℕ) := BinaryTransform.Word b

variable {I : Type} {s t : Bank I} {n m k : ℕ}

def Multiplication (n k : ℕ) :=
  ∀ {a b : I → ℕ} {s : Bank I}, Word s a → Word s b → Fits n a → Fits n b →
    ∃ t, Run s k t ∧ Word t (fun x => a x*b x)

abbrev Residue (s : Bank I) {n : ℕ} (a : I → Mod n) := Word s (fun x => (a x).val)
abbrev Array (s : Bank I) {n : ℕ} (k : ℕ) (f : I → ℕ → Mod n) :=
  Block s k (fun x i => (f x i).val)

variable {a b : I → Mod n}

theorem fits (a : I → Mod n) : Fits (n+1) (fun x => (a x).val) := by
  intro x
  have h := small (a x)
  have u : 0 < (2:ℕ)^n := by positivity
  dsimp only;rw [pow_succ];omega

theorem residue_add (ha : Residue s a) (hb : Residue s b) :
    ∃ t, Run s (30*(n+3)) t ∧ Residue t (fun x => a x+b x) := by
  simpa only [Residue,plus_val] using plus_bits ha hb (fits a) (fits b)

theorem residue_sub (ha : Residue s a) (hb : Residue s b) :
    ∃ t, Run s (45*(n+3)) t ∧ Residue t (fun x => a x-b x) := by
  simpa only [Residue,minus_val] using minus_bits ha hb (fits a) (fits b)

theorem residue_mul (mul : Multiplication (I:=I) (n+1) k)
    (ha : Residue s a) (hb : Residue s b) :
    ∃ t, Run s (k+45*(n+3)) t ∧ Residue t (fun x => a x*b x) := by
  obtain ⟨u,hu,g⟩ := mul ha hb (fits a) (fits b)
  obtain ⟨v,hv,h⟩ := fold_bits (n:=n) g (fun x => Nat.mul_le_mul (small (a x)) (small (b x)))
  exact ⟨v,hu.seq hv,by simpa only [Residue,mul_val] using h⟩

theorem basic_shift (ha : Residue s a) (h : m ≤ n) :
    ∃ t, Run s (45*(n+3)) t ∧ Residue t (fun x => 2^m*a x) := by
  obtain ⟨v,e,k⟩ := fold_bits (n:=n) (ha.shift m)
    (fun x => Nat.mul_le_mul (small (a x)) (Nat.pow_le_pow_right (by decide) h))
  exact ⟨v,e,by simpa only [Residue,fold_power _ h] using k⟩

theorem turn_bits (hn : 0 < n) (ha : Residue s a) (r : ℕ) :
    ∃ t, Run s (90*(n+3)) t ∧ Residue t (fun x => 2^r*a x) := by
  have e : (2:Mod n)^r = 2^(r%(2*n)) := truncate n r
  rw [e]
  by_cases h : r%(2*n) < n
  · obtain ⟨v,k,g⟩ := basic_shift ha h.le
    exact ⟨v,k.pad (by omega),g⟩
  have ht := Nat.mod_lt r (show 0 < 2*n by omega)
  have g : (2:Mod n)^(r%(2*n)) = -(2^(r%(2*n)-n)) := by
    calc
      _ = (2:Mod n)^n * 2^(r%(2*n)-n) := by rw [← pow_add,Nat.add_sub_of_le (le_of_not_gt h)]
      _ = _ := by rw [antipode,neg_one_mul]
  obtain ⟨u,k,o⟩ := basic_shift ha (by omega : r%(2*n)-n ≤ n)
  have hz : Residue u (fun _ => (0:Mod n)) := number u _
  obtain ⟨v,hv,t⟩ := residue_sub hz o
  exact ⟨v,(k.seq hv).pad (by omega),by simpa only [g,neg_mul,zero_sub] using t⟩

end SU8.BitNetwork
