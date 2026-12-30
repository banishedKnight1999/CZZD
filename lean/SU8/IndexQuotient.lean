import SU8.IndexDivision

/-! Choose the quotient or the remainder and remove leading zeroes. A zero divisor
follows natural-number division in Lean. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
def choose (takeQ : Bool) (a b : Digits) : Output :=
  if b.isEmpty then ⟨if takeQ then [] else a,1⟩ else
    let z := divide a b
    let u := if takeQ then z.quotient else z.residue
    ⟨store u,z.steps+2*u.length+1⟩

theorem choose_spec (e : Canonical a) (v : Canonical b) (i : Bool) :
    Holds (if i then read a / read b else read a % read b) (choose i a b).value := by
  rw [choose]
  by_cases h : b = []
  · rw [h]
    cases i
    · simpa only [List.isEmpty_nil,if_true,Bool.false_eq_true,if_false,read,Nat.mod_zero]
        using (show Holds (read a) a from ⟨rfl,e⟩)
    simp only [List.isEmpty_nil,if_true,read,Nat.div_zero]
    exact ⟨rfl,Or.inl rfl⟩
  have d := divide_spec (v.pos h) a
  rw [if_neg (show ¬ b.isEmpty = true by simpa using h)]
  constructor
  · simp only [read_store]
    cases i
    · exact d.2
    exact d.1
  exact canonical _

theorem quotient_length (a b : Digits) :
    (divide a b).quotient.length = a.length := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [divide];split <;> simp only [List.length_cons,ih]

theorem choose_cost (e : Canonical b) (a : Digits) (i : Bool) :
    (choose i a b).steps ≤ 2+a.length*(32*(b.length+2))+2*(a.length+b.length) := by
  rw [choose]
  split
  · dsimp only;omega
  rename_i h
  have z := e.pos (by simpa using h)
  have w := division_step z a
  have := w.packed.bound (w.lt.trans (fits b))
  have := divide_cost z a
  split <;> simp only [quotient_length] <;> omega

end SU8.IndexBits
