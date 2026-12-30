import SU8.TwosComplement

/-! Concatenate signed fields without padding. The inverse reads
the prescribed number of fields and returns the untouched suffix. -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def sequence {p : ℕ} : {n : ℕ} → (Fin n → Digit p) → List Bool
  | 0, _ => []
  | _+1, f => fieldBits (f 0) ++ sequence (fun i => f i.succ)

def scan (p : ℕ) : (n : ℕ) → List Bool → (Fin n → ℤ) × List Bool
  | 0, b => (Fin.elim0,b)
  | n+1, b =>
    let v := signed p (unsigned (b.take (p+9)))
    let r := scan p n (b.drop (p+9))
    (Fin.cons v r.1,r.2)

theorem sequence_length {n : ℕ} (f : Fin n → Digit p) :
    (sequence f).length = n*(p+9) := by
  induction n with
  | zero => simp [sequence]
  | succ n ih =>
    rw [sequence,List.length_append,fieldBits,binary_length,ih,Nat.succ_mul,add_comm]

theorem scan_sequence {n : ℕ} (f : Fin n → Digit p) (b : List Bool) :
    scan p n (sequence f ++ b) = (fun i => (f i).val,b) := by
  induction n with
  | zero =>
    simp only [sequence,List.nil_append,scan]
    refine Prod.ext ?_ rfl
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [sequence,List.append_assoc,scan,(read_field _ _).1,(read_field _ _).2,ih]
    refine Prod.ext ?_ rfl
    funext i
    cases i using Fin.cases <;> rfl

end SU8.WireFormat
