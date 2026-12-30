import SU8.IndexQuotient
import SU8.IndexPower
import SU8.IndexLog
import SU8.IndexOps

/-! Explicit bit-string implementations justify the seven control instructions and
their charges. Division and remainder include zero divisors. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
def apply : Arith → Digits → Digits → Output
  | .plus,a,b => ⟨add a b,columns a b⟩
  | .minus,a,b => ⟨(subtract a b).1,columns a b⟩
  | .times,a,b => product a b
  | .div,a,b => choose true a b
  | .rem,a,b => choose false a b
  | .exponent,a,_ => exponent a
  | .logarithm,a,_ => count a.tail

theorem apply_spec (o : Arith) (ha : Holds x a) (hb : Holds y b) :
    Holds (o.val x y) (apply o a b).value := by
  rw [← ha.1,← hb.1]
  cases o with
  | plus => exact ⟨add_value _ _,canonical _⟩
  | minus => exact (subtract_spec _ _).1
  | times => exact product_spec _ _
  | div => exact choose_spec ha.2 hb.2 true
  | rem => exact choose_spec ha.2 hb.2 false
  | exponent => exact exponent_spec _
  | logarithm => exact logarithm_spec ha.2

theorem quadratic {k v : ℕ} (t : k+1 ≤ v) :
    2+k*(32*(k+2))+2*k ≤ 256*v*v := by
  nlinarith [Nat.mul_le_mul t t]

theorem product_bound {v : ℕ} (h : a.length+b.length+1 ≤ v) :
    (product a b).steps ≤ 256*v*v := by
  refine (product_cost a b).trans (le_trans ?_ (quadratic h))
  have u := Nat.mul_le_mul (show a.length ≤ a.length+b.length by omega)
    (show 24*(a.length+b.length+1)+2 ≤ 32*(a.length+b.length+2) by omega)
  omega

theorem choose_bound {v : ℕ} (h : a.length+b.length+1 ≤ v)
    (e : Canonical b) (i : Bool) :
    (choose i a b).steps ≤ 256*v*v := by
  refine (choose_cost e _ _).trans (le_trans ?_ (quadratic h))
  have u := Nat.mul_le_mul (show a.length ≤ a.length+b.length by omega)
    (show 32*(b.length+2) ≤ 32*(a.length+b.length+2) by omega)
  omega

theorem count_bound {v : ℕ} (h : a.length+1 ≤ v) : (count a).steps ≤ 256*v*v := by
  refine (count_cost a).trans (le_trans ?_ (quadratic h))
  have u := Nat.mul_le_mul_left a.length
    (show 24*(a.length+2)+1 ≤ 32*(a.length+2) by omega)
  omega

theorem apply_cost (o : Arith) (ha : Holds x a) (hb : Holds y b) :
    (apply o a b).steps ≤ o.cost x y := by
  have ax := ha.short
  have by' := hb.short
  have key (o : Arith) : a.length+b.length+1 ≤ volume o x y := by unfold volume;omega
  cases o with
  | plus | minus =>
    simp only [apply,columns,Arith.cost,volume]
    omega
  | times => exact product_bound (key _)
  | div => exact choose_bound (key _) hb.2 true
  | rem => exact choose_bound (key _) hb.2 false
  | exponent =>
    apply (exponent_cost a).trans
    rw [ha.1]
    simp only [Arith.cost,volume,Arith.val]
    omega
  | logarithm =>
    exact count_bound (by have := key .logarithm;rw [List.length_tail];omega :
      a.tail.length+1 ≤ volume .logarithm x y)

end SU8.IndexBits
