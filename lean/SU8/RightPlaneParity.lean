import SU8.RightPlaneTrace
import SU8.RightDiag

/-! # Explicit parity coordinates for (9.8)

In computational coordinates a Cartan factor with no ZZ term has two
parity blocks with real diagonal and purely imaginary off-diagonal.
Their action on an equatorial input makes the two orthogonal axes explicit.
-/
open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open SU8.LeftBorder SU8.RightLayers
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightPlane

def blockX (p : ℂ) : Single :=
  !![↑p.re, -↑p.im * Complex.I; -↑p.im * Complex.I, ↑p.re]
def coreXY (p q : ℂ) : Pair := parity (blockX p) (blockX q)

set_option maxHeartbeats 1000000 in
theorem spectrum_core (p q : ℂ) :
    toPair (diagonal (spectrum p q)) = coreXY p q := by
  have hw : (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) = 1/2 := by
    have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [← Complex.ofReal_mul,show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1/2 by nlinarith]
    norm_num
  rw [toPair,magic,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hw]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  simp only [mul_diagonal,Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    simp [coreXY,LeftBorder.parity,blockX,base,spectrum,Complex.star_def] <;> ring

theorem cartan_xy {K : Pair} (hk : K ∈ SU P)
    (ht : (trace (K * (J * Kᵀ * J))).im = 0) :
    ∃ (A B' C D : Single) (p q : ℂ) (z : S1),
      A ∈ SU B ∧ B' ∈ SU B ∧ C ∈ SU B ∧ D ∈ SU B ∧
      K = z.val • ((A ⊗ₖ B') * coreXY p q * (C ⊗ₖ D)) := by
  obtain ⟨L,R,x,y,z,hl,hr,he,hz⟩ := cartan_real hk ht
  obtain ⟨A,B',ha,hb,hL⟩ := lift_rotation hl
  obtain ⟨C,D,hc,hd,hR⟩ := lift_rotation hr
  obtain ⟨p,q,hp⟩ := factor_phase x y z hz
  have hh (M : M4) : toPair (z.val • M) = z.val • toPair M := by
    rw [toPair,toPair,Matrix.mul_smul,Matrix.smul_mul]
  refine ⟨_,_,_,_,p,q,z,ha,hb,hc,hd,?_⟩
  rw [← pair_bell K,he,hp,pair_mul,pair_mul,hL,hR,hh,spectrum_core,
    Matrix.mul_smul,Matrix.smul_mul]

def xy (t : ℂ) : Single := !![0,t;conj t,0]

theorem vec_xy (t : ℂ) : Vec (xy t) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [xy,Complex.star_def]
  · simp [tr2,xy]

theorem axis_z : Axis pauliZ := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  · simp [tr2,pauliZ]
  · simp [pauliZ,det_fin_two]

theorem xy_z (t : ℂ) : trace (xy t * pauliZ) = 0 := by
  simp [tr2,pauliZ,xy,Matrix.mul_apply,Fin.sum_univ_two]

theorem of_z_orthogonal {b : Single} (hb : Vec b) (hp : trace (pauliZ * b) = 0) :
    b = xy (b 0 1) := by
  have ht := hb.2
  rw [tr2] at ht
  simp only [tr2,Matrix.mul_apply,Fin.sum_univ_two] at hp
  simp [pauliZ] at hp
  ext i j
  fin_cases i <;> fin_cases j
  · change b 0 0 = 0
    linear_combination (ht + hp) / 2
  · rfl
  · exact herm10 hb.1
  · change b 1 1 = 0
    linear_combination (ht - hp) / 2

def firstXY (p q t : ℂ) :=
  (p.re : ℂ) * q.re * t + (p.im : ℂ) * q.im * conj t

def secondXY (p q t : ℂ) :=
  Complex.I * ((p.im : ℂ) * q.re * conj t - (p.re : ℂ) * q.im * t)

set_option maxHeartbeats 2400000 in
theorem action_xy (p q t : ℂ) :
    (coreXY p q)ᴴ * (xy t ⊗ₖ (1:Single)) * coreXY p q =
      (xy (firstXY p q t) ⊗ₖ (1:Single)) + (pauliZ ⊗ₖ xy (secondXY p q t)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    apply Complex.ext <;>
    simp [coreXY,LeftBorder.parity,blockX,xy,firstXY,secondXY,
      pauliZ,kroneckerMap_apply,Matrix.one_apply,Complex.star_def] <;> ring

end SU8.RightPlane
