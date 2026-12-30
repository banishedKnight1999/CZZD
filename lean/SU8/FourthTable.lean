import SU8.AnchorInterp
import SU8.Elimination

/-! The two quartic coefficient tables before projection. -/
open SU8.AnchorK SU8.Residue SU8.Residue.Code SU8.ResidueData SU8.Elimination
namespace SU8.FourthTable
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

def plus : Mat 5 := fromRows _
  [[80,136,511,742,223],
    [25,778,209,200,1000],
    [159,59,126,815,850],
    [748,367,967,357,277],
    [660,553,813,452,803]]

def minus : Mat 5 := fromRows _
  [[803,557,813,456,660],
    [732,357,42,367,261],
    [850,194,126,950,159],
    [9,200,800,778,984],
    [223,267,511,873,80]]

theorem plus_table : plus = -coeffs := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

def terms (T : Mat 5) (z : K) (k : Bool) (j : ℕ) : K :=
  if hj : j < 5 then sd T z k ⟨j,hj⟩ else 0

def grid (T : Mat 5) (z : K) : Mat 8 :=
  syl 4 4 (terms T z true) (terms T z false)

end SU8.FourthTable
