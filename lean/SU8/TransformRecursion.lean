import SU8.LimbCircuit

/-! The exact cost recurrence before taking asymptotic bounds.
Subproducts require one extra bit for the residue 2^b. -/
open SU8.BinaryTransform
namespace SU8.BitNetwork
set_option maxHeartbeats 1050000
set_option maxRecDepth 8500

variable {I : Type} {s t : Bank I} {n k r j : ℕ}

def layer (k r : ℕ) :=
  passCost (width k) (k+1) r + sumCost (width k+1) (2^k) (k+1)

theorem increase (h : Multiplication (I:=I) n k) {m : ℕ} (hw : m ≤ n) (hc : k ≤ r) :
    Multiplication (I:=I) m r := by
  intro a b s ha hb fa fb
  obtain ⟨t,e,o⟩ := h ha hb (fa.mono hw) (fb.mono hw)
  exact ⟨t,e.pad hc,o⟩

theorem recursion (h : Multiplication (I:=I) (width k+1) r) :
    Multiplication (I:=I) (2^k*2^k) (layer k r) := by
  intro a b s ha hb fa fb
  obtain ⟨u,e,p⟩ := convolution ha hb h
  have small_coeff (x : I) (i : ℕ) :
      coeff (2^k) (digit (2^k) (a x)) (digit (2^k) (b x)) i < 2^(width k+1) := by
    apply (BinaryTransform.short _ _ _ (fun j => (digit_lt _ _ j).le)
      (fun j => (digit_lt _ _ j).le) i).trans_le
    unfold modulus;rw [pow_succ]
    have : 0 < (2:ℕ)^(width k) := by positivity
    omega
  obtain ⟨_,t,g,o⟩ := assembly (2^k) (width k+1) (k+1) p (fun i _ x => small_coeff x i)
  refine ⟨t,e.seq g,?_⟩
  convert o using 1
  exact funext fun x => (multiply (fa x) (fb x)).symm

theorem layer_bound (k r : ℕ) :
    layer k r ≤ 2^(k+1)*r + 4000*(2^k*2^k)*(k+1)*2 := by
  unfold layer passCost radixCost sumCost width
  rw [pow_succ]
  have h : 2^k ≤ 2^k*2^k := Nat.le_mul_of_pos_right (2^k) (by positivity)
  have e := Nat.mul_le_mul_right k h
  nlinarith

end SU8.BitNetwork
