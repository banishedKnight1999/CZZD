import SU8.UnsignedBits

/-! Self-delimiting positive precision. Write l zeros, the leading
one, and the l remaining digits of p, with l = floor(log₂ p). -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def leader (p : ℕ) :=
  let l := Nat.log 2 p
  List.replicate l false ++ true :: binary l (p-2^l)

def zeros : List Bool → ℕ
  | false :: b => zeros b + 1
  | _ => 0

def parseLeader (b : List Bool) :=
  let l := zeros b
  let rest := b.drop (l+1)
  (2^l + unsigned (rest.take l),rest.drop l)

theorem leader_length (p : ℕ) : (leader p).length = 2*Nat.log 2 p+1 := by
  simp only [leader,List.length_append,List.length_replicate,List.length_cons,binary_length]
  omega

theorem strip (k : ℕ) (b : List Bool) :
    zeros (List.replicate k false ++ true :: b) = k ∧
      (List.replicate k false ++ true :: b).drop (k+1) = b := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,zeros,List.drop_succ_cons,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem read_leader (hp : 1 ≤ p) (b : List Bool) :
    parseLeader (leader p ++ b) = (p,b) := by
  have h1 := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ] at h2
  have lt : p-2^Nat.log 2 p < 2^Nat.log 2 p := by omega
  simp only [parseLeader,leader,List.append_assoc,List.cons_append,(strip _ _).1,
    (strip _ _).2,(split_binary _ _ _).1,(split_binary _ _ _).2,unsigned_binary _ _ lt,
    Nat.add_sub_of_le h1]

end SU8.WireFormat
