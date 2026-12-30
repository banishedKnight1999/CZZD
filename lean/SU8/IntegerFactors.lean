import SU8.IntegerSpin
import SU8.IntegerCoordinates

/-! Integer numerators of the five variable gate types in
the compensated decoder. Each contributes exactly one factor. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Encoding
open SU8.Proxy (G emb)
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.IntegerVerifier
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {p n m j k : ℕ} {α β : Type}
variable {r : ℕ}

def complexPart (a : Block p r) (i l : Fin (r+1)) :=
  packG (coord a i) (coord a l)
def realPart (a : Block p r) (i : Fin (r+1)) := packG (coord a i) 0

theorem realPart_eq (a : Block p r) (i : Fin (r+1)) :
    emb (realPart a i) = (factor a:ℂ) * ((decodePoint a).val i:ℂ) :=
  packG_eq (v:=0) (coord_real a i) (by simp)

def fullG (a : Block p 3) := spinG (factor a) (complexPart a 0 3) (complexPart a 2 1)
def redG (a : Block p 2) := spinG (factor a) (realPart a 0) (complexPart a 2 1)
def yG (a : Block p 1) := spinG (factor a) (realPart a 0) (realPart a 1)
def zG (a : Block p 1) :=
  phasesG (factor a) (complexPart a 0 1) (fun i : B => i = 0)
def pairG (e : T ≃ T) (a : Block p 1) :=
  phasesG (factor a) (complexPart a 0 1) (fun i : T => (e i).1 = (e i).2.1)

theorem small (a : Block p r) (hr : r ≤ 3) :
    factor a ≤ (4*radius p ^ 2)^1 * 2^0 := by simpa using factor_bound a hr

theorem fullG_spec (a : Block p 3) : Spec p 1 0 (fullG a) (frame (D3 a)) :=
  ⟨factor_pos a,small a (by decide),spinG_eq
    (packG_eq (coord_real a 0) (coord_real a 3)) (packG_eq (coord_real a 2) (coord_real a 1))⟩

theorem redG_spec (a : Block p 2) : Spec p 1 0 (redG a) (zeroZ (D2 a)) := by
  rw [z_eq]
  exact ⟨factor_pos a,small a (by decide),spinG_eq
    (realPart_eq a 0) (packG_eq (coord_real a 2) (coord_real a 1))⟩

theorem yG_spec (a : Block p 1) : Spec p 1 0 (yG a) (Y (D1 a)) := by
  rw [y_eq]
  exact ⟨factor_pos a,small a (by decide),spinG_eq (realPart_eq a 0) (realPart_eq a 1)⟩

theorem zG_spec (a : Block p 1) : Spec p 1 0 (zG a) (rotZ (D1 a)) :=
  ⟨factor_pos a,small a (by decide),phasesG_eq (fun i : B => i=0)
    (packG_eq (coord_real a 0) (coord_real a 1))⟩

theorem pairG_spec (e : T ≃ T) (a : Block p 1) :
    Spec p 1 0 (pairG e a) (eval (edge e (D1 a))) := by
  rw [edge_diag]
  exact ⟨factor_pos a,small a (by decide),phasesG_eq (fun i : T => (e i).1 = (e i).2.1)
    (packG_eq (coord_real a 0) (coord_real a 1))⟩

end SU8.IntegerVerifier
