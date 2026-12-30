import SU8.IndexProduct

/-! Doubling a string of zero bits and writing the high one constructs the power of
two. Each copied digit is charged to an output position. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
def zeros : Digits → Output
  | [] => ⟨[],1⟩
  | i::a =>
    let v := zeros a
    let d := v.value ++ v.value
    ⟨if i then false::d else d,v.steps+v.value.length+2⟩

theorem zeros_spec (a : Digits) :
    (zeros a).value = List.replicate (read a) false := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [zeros,read,ih,two_mul]
    rw [List.replicate_add,List.replicate_add];cases i <;> rfl

theorem zeros_size (a : Digits) : (zeros a).value.length = read a := by
  rw [zeros_spec,List.length_replicate]

theorem zeros_cost (a : Digits) :
    (zeros a).steps ≤ read a+2*a.length+1 := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih =>
    simp only [zeros,read,List.length_cons,zeros_size]
    omega

def exponent (a : Digits) : Output :=
  let z := zeros a
  ⟨z.value ++ [true],z.steps+z.value.length+1⟩

theorem power (n : ℕ) :
    Holds (2^n) (List.replicate n false ++ [true]) := by
  have u : read (List.replicate n false ++ [true]) = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,read,ih,pow_succ',Bool.toNat_false,zero_add]
  refine ⟨u,Or.inr ?_⟩
  simp [u]

theorem exponent_spec (a : Digits) :
    Holds (2^read a) (exponent a).value := by
  rw [exponent,zeros_spec];exact power _

theorem exponent_cost (a : Digits) :
    (exponent a).steps ≤ 2*width (2^read a)+2*a.length := by
  have z := zeros_cost a
  simp only [exponent,zeros_size,width,Nat.log_pow (by decide : 1 < 2)]
  omega

end SU8.IndexBits
