import SU8.RightPlaneDef
import SU8.RightBasis
import SU8.AxisPlane

/-! # Exact bases for a unit axis and a traceless Hermitian vector -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane SU8.RightLayers
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightPlane

theorem axis_basis {b : Single} (hb : Axis b) :
    ∃ U : Single, U ∈ SU B ∧ U * pauliZ * Uᴴ = b := by
  obtain ⟨U,hu,he⟩ := RightAlignment.diagonal_z hb.1.1 hb.1.2 hb.2
  refine ⟨U,hu,?_⟩
  rw [← he,cov,← Matrix.mul_assoc,← Matrix.mul_assoc,(uu hu).right,
    Matrix.one_mul,Matrix.mul_assoc,(uu hu).right,Matrix.mul_one]

theorem coordinates {w : Single} (hw : Vec w) :
    ∃ (η t : Circle) (c : ℝ),
      w = basis η t * ((c:ℂ) • pauliZ) * (basis η t)ᴴ := by
  obtain ⟨V,hv,e,he⟩ := herm_diag hw.1
  have h0 := hw.2
  rw [← cov_trace (uu hv),he,trace_diagonal,Fin.sum_univ_two] at h0
  have h1 : e 1 = -e 0 := by linear_combination h0
  have h2 : (diagonal e)ᴴ = diagonal e := by rw [← he]; exact cov_h hw.1
  have h3 := congrArg (fun X : Single => (X 0 0).im) h2
  simp [Complex.star_def] at h3
  have h4 : (e 0).im = 0 := by linarith
  have h5 : e 0 = ((e 0).re:ℂ) := Complex.ext rfl h4
  have hz : diagonal e = ((e 0).re:ℂ) • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ,h1,← h5,diagonal_apply]
  let H := cov Vᴴ pauliZ
  have hh : Hᴴ = H := cov_h (by ext i j;fin_cases i <;> fin_cases j <;> simp [pauliZ])
  have hzu : Un pauliZ := by
    rw [Un]; ext i j;fin_cases i <;> fin_cases j <;>
      simp [pauliZ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have hu : Un H := ((uu hv).adj.adj.mul hzu).mul (uu hv).adj
  have ht : H.trace = 0 := by
    rw [show H = cov Vᴴ pauliZ from rfl,cov_trace (uu hv).adj]
    simp [Matrix.trace,Fin.sum_univ_two,pauliZ]
  obtain ⟨η,hη⟩ := Rotation.circle_root (argument (H 0 1))
  obtain ⟨t,ht'⟩ := polar_entry hh hu ht η ‖H 0 1‖ (by rw [hη,recover_argument])
  refine ⟨η,t,(e 0).re,?_⟩
  have eq : w = ((e 0).re:ℂ) • H := by
    rw [← uncov (uu hv) w,he,hz]
    simp only [H,cov,Matrix.mul_smul,Matrix.smul_mul]
  rw [eq,ht',Matrix.mul_smul,Matrix.smul_mul]

end SU8.RightPlane
