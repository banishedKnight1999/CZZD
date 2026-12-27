import SU8.RightAxis
import SU8.LeftParity

/-! # Closing both meridian constraints in (9.11)
Use a frame for d and a frame for w. The first transformed one-body
term has zero diagonal. A single homogeneous circle equation kills the
entire correlation. The same construction applies when w is zero. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane SU8.RightLayers
open SU8.LeftBorder
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.RightPlane

def motion (u z : Circle) : Pair :=
  (z.val.re:ℂ) • (1:Pair) + ((z.val.im:ℂ)*Complex.I) • (eqAxis u ⊗ₖ pauliZ)

def effect (b : ℂ) (c : ℝ) : Pair :=
  bare b ⊗ₖ (1:Single) + pauliZ ⊗ₖ ((c:ℂ) • pauliZ)

/- In the two Z sectors, the traceless diagonal entries after rotation
are opposite multiples of c Re(z²) + Im(conj(u)b) Im(z²). The off-diagonal
entries match identically, so the rotated observable acts on wire two alone. -/
set_option maxHeartbeats 1100000 in
theorem motion_solve (u : Circle) (b : ℂ) (c : ℝ) :
    ∃ (z : Circle) (q : ℂ),
      (motion u z)ᴴ * effect b c * motion u z = bare q ⊗ₖ (1:Single) := by
  obtain ⟨z,he,_⟩ := pair_circle c (conj u.val * b).im 0 0 (by ring)
  have hp := congrArg Complex.re (conj_unit u)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.one_re,neg_mul,
    sub_neg_eq_add] at hp
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] at he
  refine ⟨z,((motion u z)ᴴ * effect b c * motion u z) (1,0) (0,0),?_⟩
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [motion,effect,bare,eqAxis,pauliZ,kroneckerMap_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply,Complex.star_def,
      show (0:P) ≠ (0,1) by decide,
      show (0:P) ≠ (1,0) by decide,show (1:P) ≠ (0,1) by decide,
      show (1:P) ≠ (1,0) by decide,show ((0,1):P) ≠ 0 by decide,
      show ((1,0):P) ≠ 0 by decide,show ((0,1):P) ≠ 1 by decide,
      show ((1,0):P) ≠ 1 by decide] <;>
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;>
    first | ring1 | linear_combination he - c*z.val.im^2 * hp
          | linear_combination -he + c*z.val.im^2 * hp

theorem perpendicular {v d U : Single} (hv : Vec v) (ho : trace (v*d) = 0)
    (hu : Un U) (hd : U * pauliZ * Uᴴ = d) :
    ∃ b : ℂ, v = U * bare b * Uᴴ := by
  let H := cov U v
  have ht : H.trace = 0 := (cov_trace hu v).trans hv.2
  have hs : Hᴴ = H := cov_h hv.1
  have h' : trace (pauliZ * H) = 0 := by
    rw [show H = cov U v from rfl,cov,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_cycle,← Matrix.mul_assoc U,hd,trace_mul_comm,ho]
  have h := (RightAlignment.entries H).1.symm.trans ht
  have h1 := (RightAlignment.entries H).2.symm.trans h'
  have h2 : H 0 0 = 0 := by linear_combination h/2 + h1/2
  have h3 : H 1 1 = 0 := by linear_combination h/2 - h1/2
  have h4 : H 0 1 = conj (H 1 0) := congrArg (fun A : Single => A 0 1) hs.symm
  have e : H = bare (H 1 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bare,h2,h3,h4]
  refine ⟨H 1 0,?_⟩
  rw [← e,show H = cov U v from rfl,cov,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hu.right,Matrix.one_mul,Matrix.mul_assoc,hu.right,Matrix.mul_one]
end SU8.RightPlane
