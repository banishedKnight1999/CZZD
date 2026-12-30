import SU8.BitAdder
import SU8.FieldLayout

/-! Big-endian binary blocks. The decoder consumes the leading
bits first. Emission uses the individual wires of one integer. -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def binary (k a : ℕ) : List Bool :=
  (List.ofFn (fun j : Fin k => a.testBit j.val)).reverse

def unsigned (b : List Bool) := b.foldl (fun v d => 2*v+d.toNat) 0

theorem binary_length (k a : ℕ) : (binary k a).length = k := by
  simp [binary]

theorem binary_succ (k a : ℕ) :
    binary (k+1) a = binary k (a/2) ++ [a.testBit 0] := by
  simp only [binary,List.ofFn_succ,List.reverse_cons,Fin.val_zero,Fin.val_succ,Nat.testBit_div_two]

theorem unsigned_binary (k a : ℕ) (h : a < 2^k) :
    unsigned (binary k a) = a := by
  induction k generalizing a with
  | zero =>
    have e : a=0 := by simpa using h
    simp [binary,unsigned,e]
  | succ k ih =>
    rw [pow_succ] at h
    have t := ih (a/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
    rw [binary_succ,unsigned,List.foldl_append]
    change 2 * unsigned (binary k (a/2)) + (a.testBit 0).toNat = _
    rw [t,SU8.BitNetwork.unit_bit,add_comm,Nat.mod_add_div]

theorem split_binary (k a : ℕ) (b : List Bool) :
    (binary k a ++ b).take k = binary k a ∧ (binary k a ++ b).drop k = b := by
  have eq := binary_length k a
  exact ⟨by simpa only [eq] using (List.take_left (l₁:=binary k a) (l₂:=b)),
    by simpa only [eq] using (List.drop_left (l₁:=binary k a) (l₂:=b))⟩

end SU8.WireFormat
