import SU8.SparseStart

/-! Six residues per matrix element. The small hexadecimal blocks
are read as 655 ten-bit coefficients. The equalities to the exterior
calculation are checked in both components in the entry files. -/
open SU8.PackedCubic SU8.PackedLane SU8.Radical
noncomputable section
namespace SU8.MarkerValues
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

def fields : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => x%1024 :: fields n (x/1024)

theorem field_length (n x : ℕ) : (fields n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [fields,ih]

def item (x : ℕ) : PackedLane.Word := word (fields size x) (field_length _ _).le
def three (a b c : ℕ) : R := ⟨item a,item b,item c⟩

def same (x y : R) := x.a.value = y.a.value ∧ x.b.value = y.b.value ∧ x.c.value = y.c.value

theorem same_eq {x y : R} (h : same x y) : x = y :=
  CubicRing.Elem.ext (PackedLane.Word.ext h.1) (PackedLane.Word.ext h.2.1)
    (PackedLane.Word.ext h.2.2)

def read (q : R) (v : R × R) : Pair q := ⟨v.1,v.2⟩
def opposite (v : R × R) : R × R := (-v.1,-v.2)

theorem entry {q : R} (x : Pair q) (v : R × R)
    (h : same x.a v.1 ∧ same x.b v.2) : x = read q v :=
  Pair.ext (same_eq h.1) (same_eq h.2)

end SU8.MarkerValues
