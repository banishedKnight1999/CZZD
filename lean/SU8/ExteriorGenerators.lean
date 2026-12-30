import SU8.SpinChart

/-! Explicit entries of the alternating forms in the physical
order 00, 01, 10, 11. The two embeddings exchange the families. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart
noncomputable section
namespace SU8.ExteriorPair
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R]

def familyAt (i : R) : Family R :=
  ![!![0,0,-i,0; 0,0,0,i; i,0,0,0; 0,-i,0,0],
    !![0,0,1,0; 0,0,0,1; -1,0,0,0; 0,-1,0,0],
    !![0,0,0,i; 0,0,i,0; 0,-i,0,0; -i,0,0,0]]

theorem entries (i : R) (hi : i^2 = -1) :
    generators i = familyAt i := by
  have hs : i*i = -1 := by rw [← sq,hi]
  funext a
  ext j k
  fin_cases a <;> fin_cases j <;> fin_cases k <;>
    simp (config := { decide := true }) [familyAt,generators,tensor,pauli,Matrix.mul_apply,
      Fin.sum_univ_four,Matrix.one_apply,
      show (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 0 = (0,0) by rfl,
      show (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 1 = (0,1) by rfl,
      show (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 2 = (1,0) by rfl,
      show (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm 3 = (1,1) by rfl,
      hs,← mul_assoc]

theorem skew (i : R) (hi : i^2 = -1) (a : Fin 3) :
    (generators i a)ᵀ = -generators i a := by
  rw [entries i hi]
  ext j k
  fin_cases a <;> fin_cases j <;> fin_cases k <;> simp [familyAt]

end SU8.ExteriorPair
