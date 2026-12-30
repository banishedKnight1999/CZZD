import SU8.ColumnAdder

/-! Schoolbook multiplication of control indices. One fixed charge per column covers
the full-adder truth tables and normalization. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
structure Output where
  value : Digits
  steps : ℕ

def columns (a b : Digits) := 24*(max a.length b.length+1)

def product : Digits → Digits → Output
  | [],_ => ⟨[],1⟩
  | i::a,b =>
    let z := product a b
    let d := if i then b else []
    let w := false::z.value
    ⟨add w d,z.steps+columns w d+2⟩

theorem product_spec (a b : Digits) : Holds (read a*read b) (product a b).value := by
  induction a with
  | nil => exact ⟨by simp [read,product],Or.inl rfl⟩
  | cons i a ih =>
    constructor
    · cases i <;> simp only [product,add_value,read,ih.1,Bool.toNat_false,Bool.toNat_true,
        Bool.false_eq_true,if_false,if_true] <;> ring
    exact canonical _

theorem product_size (a b : Digits) :
    (product a b).value.length ≤ a.length+b.length := by
  apply (product_spec a b).2.bound
  rw [(product_spec a b).1,pow_add]
  exact Nat.mul_lt_mul'' (fits a) (fits b)

theorem product_cost (a b : Digits) :
    (product a b).steps ≤ 1+a.length*(24*(a.length+b.length+1)+2) := by
  induction a with
  | nil => exact Nat.le_add_right _ _
  | cons i a ih =>
    have w := product_size a b
    have d : (if i then b else []).length ≤ b.length := by cases i <;> simp
    have f := Nat.mul_le_mul_left a.length
      (show 24*(a.length+b.length+1)+2 ≤ 24*(a.length+1+b.length+1)+2 by omega)
    simp only [product,columns,List.length_cons]
    rw [Nat.succ_mul a.length]
    omega

end SU8.IndexBits
