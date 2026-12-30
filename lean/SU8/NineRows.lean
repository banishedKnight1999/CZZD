import SU8.RowTravel

/-! The 42 hemisphere decisions and 63 rounded integers in their
physical slots. Rows 3, 6 and 7 have two varying couplings. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def packets (p : ℕ) (x : QIS63) : Packets p :=
  (dFull p ∘ ![x.in1,x.mid3,x.out2,x.out3],dRed p ∘ x.v2,dRed p ∘ x.v3,
    dCircle p ∘ ![x.outY,x.outZ,x.y6,x.y7],
    dCircle p ∘ x.p12,dCircle p ∘ x.p13,dCircle p ∘ x.p23)

def row (x : QIS63) : Fin 9 → Gate :=
  ![K x 0,
    K x 1 * (E23 (x.p23 0) * E13 (x.p13 0) * E12 (x.p12 0)),
    K x 2 * (E23 (x.p23 1) * E13 (x.p13 1) * E12 (x.p12 1)),
    K x 3 * (E23 (x.p23 2) * E12 (x.p12 2)),
    K x 4 * (E23 (x.p23 3) * E13 (x.p13 2) * E12 (x.p12 3)),
    K x 5 * (E23 (x.p23 4) * E13 (x.p13 3) * E12 (x.p12 4)),
    K x 6 * (E23 (x.p23 5) * E13 (x.p13 4)),
    K x 7 * (E23 (x.p23 6) * E13 (x.p13 5)),
    K x 8 * (E23 (x.p23 7) * E13 (x.p13 6) * E12 (x.p12 5))]

def rowSign (x : QIS63) : Fin 9 → Bool :=
  ![(nFull x.in1 ^^ (nRed (x.v2 0) ^^ nRed (x.v3 0))),
    (false ^^ (nRed (x.v2 1) ^^ nRed (x.v3 1))) ^^
      ((nCircle (x.p23 0) ^^ nCircle (x.p13 0)) ^^ nCircle (x.p12 0)),
    (false ^^ (nRed (x.v2 2) ^^ nRed (x.v3 2))) ^^
      ((nCircle (x.p23 1) ^^ nCircle (x.p13 1)) ^^ nCircle (x.p12 1)),
    (false ^^ (nRed (x.v2 3) ^^ nRed (x.v3 3))) ^^
      (nCircle (x.p23 2) ^^ nCircle (x.p12 2)),
    (false ^^ (nRed (x.v2 4) ^^ nRed (x.v3 4))) ^^
      ((nCircle (x.p23 3) ^^ nCircle (x.p13 2)) ^^ nCircle (x.p12 3)),
    (false ^^ (nRed (x.v2 5) ^^ nFull x.mid3)) ^^
      ((nCircle (x.p23 4) ^^ nCircle (x.p13 3)) ^^ nCircle (x.p12 4)),
    (false ^^ (nRed (x.v2 6) ^^ nCircle x.y6)) ^^
      (nCircle (x.p23 5) ^^ nCircle (x.p13 4)),
    (false ^^ (nRed (x.v2 7) ^^ nCircle x.y7)) ^^
      (nCircle (x.p23 6) ^^ nCircle (x.p13 5)),
    ((nCircle x.outY ^^ nCircle x.outZ) ^^ (nFull x.out2 ^^ nFull x.out3)) ^^
      ((nCircle (x.p23 7) ^^ nCircle (x.p13 6)) ^^ nCircle (x.p12 5))]

def dimRow : Fin 9 → ℕ := ![7,7,7,6,7,8,5,5,11]

private theorem row0 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 0)) (row x 0)
      (row (table (packets p x)) 0) (rowSign x 0) := by
  have h := start_row (fullTravel p x.in1) (redTravel p (x.v2 0)) (redTravel p (x.v3 0))
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row1 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 1)) (row x 1)
      (row (table (packets p x)) 1) (rowSign x 1) := by
  have h := one_row (identityPath p) (redTravel p (x.v2 1)) (redTravel p (x.v3 1))
      (triple p (x.p23 0) (x.p13 0) (x.p12 0))
      support3
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row2 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 2)) (row x 2)
      (row (table (packets p x)) 2) (rowSign x 2) := by
  have h := one_row (identityPath p) (redTravel p (x.v2 2)) (redTravel p (x.v3 2))
      (triple p (x.p23 1) (x.p13 1) (x.p12 1))
      support3
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row3 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 3)) (row x 3)
      (row (table (packets p x)) 3) (rowSign x 3) := by
  have h := one_row (middlePath p) (redTravel p (x.v2 3)) (redTravel p (x.v3 3))
      (pair12 p (x.p23 2) (x.p12 2))
      support12
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row4 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 4)) (row x 4)
      (row (table (packets p x)) 4) (rowSign x 4) := by
  have h := one_row (identityPath p) (redTravel p (x.v2 4)) (redTravel p (x.v3 4))
      (triple p (x.p23 3) (x.p13 2) (x.p12 3))
      support3
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row5 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 5)) (row x 5)
      (row (table (packets p x)) 5) (rowSign x 5) := by
  have h := one_row (middlePath p) (redTravel p (x.v2 5)) (fullTravel p x.mid3)
      (triple p (x.p23 4) (x.p13 3) (x.p12 4))
      support3
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row6 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 6)) (row x 6)
      (row (table (packets p x)) 6) (rowSign x 6) := by
  have h := one_row (identityPath p) (redTravel p (x.v2 6)) (yTravel p x.y6)
      (pair13 p (x.p23 5) (x.p13 4))
      support13
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row7 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 7)) (row x 7)
      (row (table (packets p x)) 7) (rowSign x 7) := by
  have h := one_row (identityPath p) (redTravel p (x.v2 7)) (yTravel p x.y7)
      (pair13 p (x.p23 6) (x.p13 5))
      support13
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

private theorem row8 (p : ℕ) (x : QIS63) :
    Close (travelLength p (dimRow 8)) (row x 8)
      (row (table (packets p x)) 8) (rowSign x 8) := by
  have h := one_row (outputTravel p x.outY x.outZ) (fullTravel p x.out2) (fullTravel p x.out3)
      (triple p (x.p23 7) (x.p13 6) (x.p12 5))
      support3
  simpa [dimRow,row,K,local8,packets,rowSign,fFull,fRed,fCircle] using h

theorem rows (p : ℕ) (x : QIS63) (i : Fin 9) :
    Close (travelLength p (dimRow i)) (row x i)
      (row (table (packets p x)) i) (rowSign x i) := by
  fin_cases i
  · exact row0 p x
  · exact row1 p x
  · exact row2 p x
  · exact row3 p x
  · exact row4 p x
  · exact row5 p x
  · exact row6 p x
  · exact row7 p x
  · exact row8 p x

end SU8.Rounding
