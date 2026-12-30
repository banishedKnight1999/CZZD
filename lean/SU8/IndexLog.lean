import SU8.IndexProduct

/-! Count the remaining positions after dropping one bit of the canonical operand.
This implements the base-two floor logarithm, including the convention at zero. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
def count : Digits → Output
  | [] => ⟨[],1⟩
  | _::a =>
    let v := count a
    ⟨add v.value [true],v.steps+columns v.value [true]+1⟩

theorem count_spec (a : Digits) : Holds a.length (count a).value := by
  induction a with
  | nil => exact ⟨rfl,Or.inl rfl⟩
  | cons i a ih =>
    constructor
    · rw [count,List.length_cons]
      exact (add_value _ _).trans (congrArg (· + 1) ih.1)
    exact canonical _

theorem count_length (a : Digits) : (count a).value.length ≤ a.length :=
  (count_spec _).2.bound (by rw [(count_spec a).1];exact Nat.lt_two_pow_self)

theorem count_cost (a : Digits) : (count a).steps ≤ 1+a.length*(24*(a.length+2)+1) := by
  induction a with
  | nil => exact Nat.le_add_right _ _
  | cons i a ih =>
    have h := count_length a
    rw [List.length_cons,Nat.succ_mul a.length,count]
    have d := Nat.mul_le_mul_left a.length
      (show 24*(a.length+2)+1 ≤ 24*(a.length+1+2)+1 by omega)
    simp only [columns,List.length_cons,List.length_nil]
    omega

theorem logarithm_spec (h : Canonical a) : Holds (Nat.log 2 (read a)) (count a.tail).value := by
  rw [h.log,← List.length_tail]
  exact count_spec _

end SU8.IndexBits
