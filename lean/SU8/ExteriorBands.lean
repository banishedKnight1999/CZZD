import SU8.SparseWedge
import SU8.SpinChart

/-! Sparse basis coefficients in the two fixed components. -/
open SU8.Residue SU8.PolarPolynomial SU8.SpinChart
noncomputable section
namespace SU8.SparseWedge

def bands (i : K) : Band K :=
  ![(⟨0,2,-i⟩,⟨1,3,i⟩),(⟨0,2,1⟩,⟨1,3,1⟩),(⟨0,3,i⟩,⟨1,2,i⟩)]

theorem basis_plus : dense (bands 469) = generators (469:K) := by
  have h : ∀ (a : Fin 3) (i j : Fin 4), dense (bands 469) a i j = generators (469:K) a i j := by
    decide +kernel
  exact funext fun a => Matrix.ext (h a)

theorem basis_minus : dense (bands (-469)) = generators (-469:K) := by
  have h : ∀ (a : Fin 3) (i j : Fin 4), dense (bands (-469)) a i j = generators (-469:K) a i j := by
    decide +kernel
  exact funext fun a => Matrix.ext (h a)

variable {R : Type} [CommRing R]

theorem lifted (φ : K →+* R) {i : K} (h : dense (bands i) = generators i) :
    dense (transport φ (bands i)) = generators (φ i) := by
  rw [← dense_map,h,generators_map]

theorem plus_lifted (φ : K →+* R) :
    dense (transport φ (bands 469)) = generators (469:R) := by
  rw [lifted φ basis_plus,map_ofNat]
theorem minus_lifted (φ : K →+* R) :
    dense (transport φ (bands (-469))) = generators (-469:R) := by
  rw [lifted φ basis_minus,map_neg,map_ofNat]

end SU8.SparseWedge
