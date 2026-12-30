import SU8.PolarReadout

/-! At real points the complexified exterior marker is the real
Gram difference used to test the physical polar branch. -/
open Matrix SU8.PolarPolynomial SU8.PolarFactors SU8.ExteriorPair
open SU8.Marker
open scoped ComplexConjugate
noncomputable section
namespace SU8.RealMarker
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000

abbrev axes := AxisTheorem.generators

theorem exterior (X : M4) :
    ExteriorPair.N Complex.I X = scale ℂ^2 • Marker.N axes X := by
  have h : family (starRingEnd ℂ) (SpinChart.generators Complex.I) =
      SpinChart.generators (-Complex.I) := by
    rw [SpinChart.generators_map,Complex.conj_I]
  rw [ExteriorPair.N,← h]
  have e (j : Fin 3) : (family (starRingEnd ℂ) (SpinChart.generators Complex.I) j)ᵀ =
      (axes j)ᴴ := rfl
  have f : SpinChart.generators Complex.I = axes := rfl
  ext i j
  simp only [wedge,e,Marker.N,Matrix.smul_apply,smul_eq_mul]
  rw [f,scale_eq]
  ring

theorem real_sym (A : M3) :
    symAt (1/2) A Aᴴ = Complex.ofRealHom.mapMatrix (gramDiff A) := by
  let D := A*Aᴴ-Aᴴ*A
  have h : Dᴴ = D := by
    simp only [D,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose]
  ext i j
  have he : conj (D i j) = D j i := congrFun (congrFun h j) i
  change (1/2:ℂ)*(D i j+D j i) = ((D i j).re:ℂ)
  rw [← he,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem sym_scaled (A : M3) (r : ℂ) :
    symAt (1/2) (r • A) (r • Aᴴ) = r^2 • symAt (1/2) A Aᴴ := by
  simp only [symAt,smul_mul_assoc,mul_smul_comm,← smul_sub,transpose_smul,← smul_add]
  module

theorem evaluated (X : M4) :
    (symAt (1/2) (ExteriorPair.N Complex.I X) (ExteriorPair.N Complex.I Xᴴ)).det =
      (scale ℂ^4)^3 * ((F axes X):ℂ) := by
  rw [exterior,exterior,N_adjoint,sym_scaled,real_sym,det_smul,Fintype.card_fin,
    ← RingHom.map_det,← pow_mul (scale ℂ) 2 2]
  rfl

theorem adjoint_L (K : M4) (r : ℝ) :
    PolarFactors.L Kᴴ K (Polar.s K) r = (Polar.L K r)ᴴ := by
  rw [factor_left,Polar.L,Polar.D,conjTranspose_mul,conjTranspose_sub,conjTranspose_smul,
    conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_add]

theorem at_L (K : M4) (r : ℝ) :
    observe (1/2) Complex.I K Kᴴ (Polar.s K) r =
      (scale ℂ^4)^3 * ((F axes (Polar.L K r)):ℂ) := by
  have h : PolarFactors.L K Kᴴ (Polar.s K) r = Polar.L K r := by
    rw [PolarFactors.L,Polar.L,Polar.D,Complex.ofReal_add]
  rw [observe,adjoint_L,h,evaluated]

end SU8.RealMarker
