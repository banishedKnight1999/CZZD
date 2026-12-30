import SU8.PackedMarker
import SU8.ExteriorBands

/-! Evaluate N(L) by the four nonzero upper-triangular pairs,
then take the determinant of the symmetric commutator. -/
open Matrix SU8.PolarPolynomial SU8.Radical SU8.SpinChart SU8.Residue
open SU8.PackedMarker SU8.PackedCubic SU8.SparseWedge SU8.PackedFactors
noncomputable section
namespace SU8.SparseMarker
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1100

def frame (O : Signals K) : Split R :=
  let P := SpinChart.change includeK O
  split z (combine P (direction (tx P) (tz P) z c))

def A (O : Signals K) := (frame O).k₀
def B (O : Signals K) := (frame O).k₁
def W := square z
def D₀ (O : Signals K) := gram₀ W (A O) (B O)
def D₁ (O : Signals K) := gram₁ (A O) (B O)
def sigma (O : Signals K) := sumPair (D₀ O)
def Q (O : Signals K) := productPair W (D₀ O) (D₁ O)
def L (O : Signals K) := polar₀ W (sigma O) (A O) (B O) (D₀ O) (D₁ O)
def J (O : Signals K) := polar₁ (sigma O) (A O) (B O) (D₀ O) (D₁ O)
def P (O : Signals K) := affine (Q O) (L O) (A O)
def T (O : Signals K) := affine (Q O) (J O) (B O)

def sparse (O : Signals K) (i : K) : Band (Pair (Q O)) :=
  transport ((Radical.base (Q O)).comp includeK) (bands i)

def act (O : Signals K) (i : K) := contraction (sparse O i) (sparse O (-i))

def X (O : Signals K) (i : K) :=
  act O i (P O) (P O) + Radical.base (Q O) W • act O i (T O) (T O)

def Y (O : Signals K) (i : K) := act O i (P O) (T O) + act O i (T O) (P O)

def result (O : Signals K) (i : K) := fastScore (X O i) (Y O i)

end SU8.SparseMarker
