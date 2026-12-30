import SU8.RadixCircuit
import SU8.LimbExpansion

/-! One pointwise product per frequency. All other operations in
the three transforms are additions, subtractions and shifts. -/
open SU8.BinaryTransform
namespace SU8.BitNetwork
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500

variable {I : Type} {s t : Bank I} {n k r j : ℕ}

theorem pointwise {a b : I → ℕ → Mod n} (ha : Array s k a) (hb : Array s k b)
    (hm : Multiplication (I:=I) (n+1) r) :
    ∃ t, Run s (k*(r+45*(n+3))) t ∧ Array t k (fun x i => a x i * b x i) := by
  apply vector
  intro i hi t e
  exact residue_mul (a:=fun x => a x i) (b:=fun x => b x i) hm
    ((ha _ hi).mono e) ((hb _ hi).mono e)

def passCost (n k r : ℕ) :=
  radixCost n k + radixCost n k + 2^k*(r+45*(n+3)) + radixCost n k + 2^k*(90*(n+3))

theorem pipeline {a b : I → ℕ → Mod n} (hn : 0 < n) (e d : ℕ)
    (ha : Array s (2^k) a) (hb : Array s (2^k) b)
    (hm : Multiplication (I:=I) (n+1) r) :
    ∃ t, Run s (passCost n k r) t ∧
      Array t (2^k) (fun x i => 2^d *
        fft k (2^e) (fun j => fft k (2^e) (a x) j * fft k (2^e) (b x) j) (reverse (2^k) i)) := by
  obtain ⟨u,hu,f⟩ := transform_cost hn e ha
  obtain ⟨v,hv,g⟩ := transform_cost (f:=b) hn e (hb.mono hu)
  obtain ⟨y,hy,h⟩ := pointwise (a:=fun x => fft k (2^e) (a x)) (f.mono hv) g hm
  obtain ⟨z,hz,w⟩ := transform_cost hn e h
  let c := fun x => fft k (2^e:Mod n) (fun j => fft k (2^e) (a x) j * fft k (2^e) (b x) j)
  have h₀ : ∃ t, Run z (2^k*(90*(n+3))) t ∧
      Array t (2^k) (fun x i => 2^d * c x (reverse (2^k) i)) := by
    apply vector
    intro i hi t ht
    exact turn_bits (a:=fun x => c x (reverse (2^k) i)) hn ((w _ (reverse_lt hi)).mono ht) d
  obtain ⟨t,ht,o⟩ := h₀
  exact ⟨t,(((hu.seq hv).seq hy).seq hz).seq ht,o⟩

def padded (k x : ℕ) : ℕ → Mod (width k) :=
  pad (2^k) (fun i => digit (2^k) x i)

theorem padded_word {a : I → ℕ} (h : Word s a) (k : ℕ) :
    Array s (2^(k+1)) (fun x => padded k (a x)) := by
  intro i _
  by_cases e : i < 2^k
  · have m (x : I) : digit (2^k) (a x) i < modulus (width k) := by
      apply (digit_lt _ _ _).trans_le
      exact (Nat.pow_le_pow_right (by decide) (show 2^k ≤ width k by unfold width;omega)).trans
        (Nat.le_succ _)
    convert (h.div (2^k*i)).mod (2^k) using 1
    funext x
    simp only [padded,pad,if_pos e,ZMod.val_natCast,Nat.mod_eq_of_lt (m x)]
    rfl
  · simp only [padded,pad,if_neg e,ZMod.val_zero]
    exact number s _

theorem convolution {a b : I → ℕ} (ha : Word s a) (hb : Word s b)
    (hm : Multiplication (I:=I) (width k+1) r) :
    ∃ t, Run s (passCost (width k) (k+1) r) t ∧
      Block t (2^(k+1)) (fun x => coeff (2^k) (digit (2^k) (a x)) (digit (2^k) (b x))) := by
  obtain ⟨t,e,h⟩ := pipeline (by unfold width;positivity) 4 (adjust k)
    (padded_word ha k) (padded_word hb k) hm
  refine ⟨t,e,?_⟩
  intro i hi
  convert h i hi using 1
  funext x
  exact (readout k (digit (2^k) (a x)) (digit (2^k) (b x))
    (fun j => (digit_lt _ _ j).le) (fun j => (digit_lt _ _ j).le) hi).symm

end SU8.BitNetwork
