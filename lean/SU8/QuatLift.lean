import SU8.Cartan

open Matrix SU8.Word
open scoped ComplexConjugate
noncomputable section
namespace SU8.Cartan

/-- The inverse direction of `quatW_su`, with the same order of coordinates. -/
theorem quatW_exists {U : Single} (h : U ∈ SU B) :
    ∃ r : Rv, unitVec r ∧ U = quatW r := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at h
  have ha : Uᴴ = U.adjugate := by
    calc
      Uᴴ = Uᴴ * (U * U.adjugate) := by rw [mul_adjugate,h.2,one_smul,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,h.1,Matrix.one_mul]
  rw [adjugate_fin_two] at ha
  have hb : U 1 1 = star (U 0 0) := (congrArg (fun V : Single => V 0 0) ha).symm
  have hc : U 1 0 = -star (U 0 1) := by
    have e : star (U 0 1) = -U 1 0 := congrArg (fun V : Single => V 1 0) ha
    rw [e,neg_neg]
  refine ⟨![(U 0 0).re,(U 0 1).im,(U 0 1).re,(U 0 0).im],?_,?_⟩
  · have hd := h.2
    rw [det_fin_two,hb,hc] at hd
    have hn := congrArg Complex.re hd
    simp [Complex.star_def] at hn
    simp only [unitVec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      quad2, quad3]
    change (U 0 0).re * (U 0 0).re + (U 0 1).im * (U 0 1).im + (U 0 1).re * (U 0 1).re + (U 0 0).im * (U 0 0).im = 1
    convert hn using 1
    ring
  · change U = spin (((U 0 0).re:ℂ) + (U 0 0).im * Complex.I) (((U 0 1).re:ℂ) + (U 0 1).im * Complex.I)
    rw [show ((U 0 0).re:ℂ) + (U 0 0).im * Complex.I = U 0 0 from Complex.re_add_im _,
        show ((U 0 1).re:ℂ) + (U 0 1).im * Complex.I = U 0 1 from Complex.re_add_im _]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact hc
    · exact hb

end SU8.Cartan
