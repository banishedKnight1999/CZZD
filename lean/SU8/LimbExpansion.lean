import SU8.TransformProduct

/-! Little-endian limb expansion and exact reassembly of the
integer convolution. Carries may span several limbs. -/
open Finset
namespace SU8.BinaryTransform
set_option maxHeartbeats 950000

def digit (b x i : ℕ) := (x/2^(b*i)) % 2^b

def assemble (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * 2^(b*i)

theorem digit_lt (b x i : ℕ) : digit b x i < 2^b := Nat.mod_lt _ (by positivity)

theorem expand (b n x : ℕ) :
    assemble b n (digit b x) + x/2^(b*n)*2^(b*n) = x := by
  induction n with
  | zero => simp [assemble]
  | succ n ih =>
    rw [assemble,sum_range_succ,digit,Nat.mul_succ,pow_add,← Nat.div_div_eq_div_mul]
    rw [assemble] at ih
    have e := Nat.mod_add_div (x/2^(b*n)) (2^b)
    calc
      _ = (∑ i ∈ range n, digit b x i * 2^(b*i)) +
          (x/2^(b*n) % 2^b + 2^b*(x/2^(b*n)/2^b))*2^(b*n) := by ring
      _ = _ := by rw [e,ih]

theorem expand_eq {b n x : ℕ} (hx : x < 2^(b*n)) : assemble b n (digit b x) = x := by
  simpa [Nat.div_eq_of_lt hx] using expand b n x

theorem assemble_coeff (b m : ℕ) (f g : ℕ → ℕ) :
    assemble b (2*m) (coeff m f g) = assemble b m f * assemble b m g := by
  simp only [assemble,coeff,sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have he : i+k ∈ range (2*m) := mem_range.mpr (by
    have := mem_range.mp hi
    have := mem_range.mp hk
    omega)
  rw [sum_eq_single_of_mem _ he]
  · rw [if_pos rfl,mul_add b,pow_add];ring
  · intro j _ hj
    rw [if_neg (Ne.symm hj),zero_mul]

theorem multiply {s x y : ℕ} (hx : x < 2^(2^s*2^s:ℕ)) (hy : y < 2^(2^s*2^s:ℕ)) :
    assemble (2^s) (2^(s+1)) (coeff (2^s) (digit (2^s) x) (digit (2^s) y)) = x*y := by
  rw [pow_succ',assemble_coeff,expand_eq hx,expand_eq hy]

end SU8.BinaryTransform
