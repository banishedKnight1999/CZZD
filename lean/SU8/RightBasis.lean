import SU8.RightGram
import SU8.RightLayers

open Matrix SU8.Word SU8.Cartan SU8.Junction SU8.Fiber SU8.RightLayers
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightAlignment
set_option maxHeartbeats 1000000

def eqt (i : Fin 4) : Single :=
  ![(1:Single),Complex.I • pauliX,Complex.I • pauliY,Complex.I • pauliZ] i

def rowQ (s : Col) : Single := quatW (scalarRow s)

theorem rowQ_su (s : Col) (hs : dot s s = 1) : rowQ s ∈ SU B := by
  apply quatW_su
  simpa [dot,unitVec,scalarRow,Fin.sum_univ_four] using hs

theorem rowQ_inv (t : Col) : rowQ (scalarRow t) = quatW t := by
  have he : scalarRow (scalarRow t) = t := by
    funext i;fin_cases i <;> simp [scalarRow]
  rw [rowQ,he]

theorem rowQ_trace (s : Col) (i : Fin 4) :
    trace (rowQ s * eqt i) = 2 * (s i : ℂ) := by
  fin_cases i <;> apply Complex.ext <;>
    simp [trace,eqt,rowQ,scalarRow,quatW,quat,spin,pauliX,pauliY,pauliZ,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def] <;> ring

theorem rowQ_pairing (s w : Col) : trace (rowQ w * (rowQ s)ᴴ) = 2 * (dot s w : ℂ) := by
  apply Complex.ext <;>
    simp only [trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply] <;>
    simp [rowQ,scalarRow,quatW,quat,spin,dot,Fin.sum_univ_four,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def] <;> ring

theorem diagonal_z {X : Single} (hx : Xᴴ=X) (ht : trace X = 0) (hd : X.det = -1) :
    ∃ A : Single, A ∈ SU B ∧ cov A X = pauliZ := by
  obtain ⟨A,hA,e,he⟩ := herm_diag hx
  rw [← cov_trace (uu hA),he,trace_diagonal,Fin.sum_univ_two] at ht
  rw [← cov_det (uu hA),he,det_diagonal,Fin.prod_univ_two] at hd
  have hz : e 0 ^ 2 = 1 := by linear_combination e 0 * ht - hd
  rcases sq_eq_one_iff.mp hz with h | h
  · have hj : e 1 = -1 := by linear_combination ht - h
    refine ⟨A,hA,?_⟩
    rw [he]
    ext i j;fin_cases i <;> fin_cases j <;> simp [pauliZ,h,hj]
  · have hj : e 1 = 1 := by linear_combination ht - h
    let J : Single := quat 0 0 1 0
    have hJ : J ∈ SU B := quat_su _ _ _ _ (by norm_num)
    refine ⟨A*J,(SU B).mul_mem hA hJ,?_⟩
    rw [cov_cov,he]
    ext i j;fin_cases i <;> fin_cases j <;>
      simp only [cov,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,diagonal_apply] <;>
      simp [J,quat,spin,pauliZ,h,hj]

theorem zero_skew {U : Single} (hu : U ∈ SU B) (ht : trace U = 0) :
    Uᴴ = -U := by
  obtain ⟨q,_,rfl⟩ := quatW_exists hu
  have hr := congrArg Complex.re ht
  simp [trace,quatW,quat,spin,Fin.sum_univ_two,Complex.star_def] at hr
  have hh : q 0 = 0 := by linarith
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [quatW,quat,spin,hh,Complex.star_def]

theorem diagonal_pure {U : Single} (hu : U ∈ SU B) (ht : trace U = 0) :
    ∃ A : Single, A ∈ SU B ∧ cov A (Complex.I • U) = pauliZ := by
  apply diagonal_z
  · rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,zero_skew hu ht,
      neg_smul,smul_neg,neg_neg]
  · rw [trace_smul,ht,smul_zero]
  · rw [det_smul,(mem_specialUnitaryGroup_iff.mp hu).2,show Fintype.card B=2 from rfl,
      Complex.I_sq,mul_one]

theorem entries (M : Single) :
    trace M = M 0 0 + M 1 1 ∧ trace (pauliZ * M) = M 0 0 - M 1 1 := by
  simp only [trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply]
  simp [pauliZ,sub_eq_add_neg]

theorem spectator_of_axis (s w : Col) (hs : dot s s = 1) {A : Single} (hA : A ∈ SU B)
    (he : cov A (Complex.I • (rowQ w * (rowQ s)ᴴ)) = pauliZ) :
      ∀ i, cov A (rowQ s * eqt i) 0 0 = (s i:ℂ) + (w i:ℂ)*Complex.I ∧
           cov A (rowQ s * eqt i) 1 1 = (s i:ℂ) + ((-w) i:ℂ)*Complex.I := by
  have hS := rowQ_su s hs
  intro i
  let M := cov A (rowQ s * eqt i)
  have h1 := (entries M).1
  have h2 := (entries M).2
  unfold M at h1 h2
  rw [cov_trace (uu hA),rowQ_trace] at h1
  rw [← he,← cov_mul (uu hA),cov_trace (uu hA),Matrix.smul_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (rowQ s)ᴴ,show (rowQ s)ᴴ * rowQ s = 1 from uu hS,Matrix.one_mul,
    trace_smul,rowQ_trace,smul_eq_mul] at h2
  constructor
  · linear_combination -h1/2 - h2/2
  · simp only [Pi.neg_apply,Complex.ofReal_neg];linear_combination -h1/2 + h2/2

theorem spectator (s w : Col) (hs : dot s s = 1) (hw : dot w w = 1) (ho : dot s w = 0) :
    ∃ A : Single, A ∈ SU B ∧
      ∀ i, cov A (rowQ s * eqt i) 0 0 = (s i:ℂ) + (w i:ℂ)*Complex.I ∧
           cov A (rowQ s * eqt i) 1 1 = (s i:ℂ) + ((-w) i:ℂ)*Complex.I := by
  have hu : rowQ w * (rowQ s)ᴴ ∈ SU B := (SU B).mul_mem (rowQ_su w hw) (adj (rowQ_su s hs))
  obtain ⟨A,hA,he⟩ := diagonal_pure hu (by rw [rowQ_pairing,ho];simp)
  exact ⟨A,hA,spectator_of_axis _ _ hs hA he⟩

end SU8.RightAlignment
