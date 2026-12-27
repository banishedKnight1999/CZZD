import SU8.Cartan
import SU8.CenterBridge
open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Reconstruct
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.AxisPlane

def eqAxis (u : Circle) : Single := !![0,conj u.val;u.val,0]

theorem realCircle (a b : ℝ) (h : a^2+b^2 = 1) :
    ‖(a : ℂ)+b*Complex.I‖ = 1 := by
  have e := Complex.sq_norm ((a : ℂ)+b*Complex.I)
  simp [Complex.normSq_apply] at e
  nlinarith [norm_nonneg ((a : ℂ)+b*Complex.I)]

theorem axis_form (η t : Circle) :
    basis η t * pauliZ * (basis η t)ᴴ =
    !![((t.val*t.val).re : ℂ), η.val*η.val*(-((t.val*t.val).im : ℂ));
       conj (η.val*η.val*(-((t.val*t.val).im : ℂ))), -((t.val*t.val).re : ℂ)] := by
  have h := conj_unit η
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basis,pauliZ,rotZ,pick,frame,rotY,spin,diagonal_mul,Matrix.mul_apply,
      Fin.sum_univ_two, Complex.star_def] <;> try ring1
  · linear_combination ((t.val.re : ℂ)^2 - (t.val.im : ℂ)^2) * h
  · linear_combination (-(t.val.re : ℂ)^2 + (t.val.im : ℂ)^2) * h

theorem polar_entry {H : Single} (hs : Hᴴ = H) (hu : Un H) (ht : H.trace = 0)
    (η : Circle) (b : ℝ) (hb : H 0 1 = η.val*η.val*(b:ℂ)) :
    ∃ t : Circle, H = basis η t * pauliZ * (basis η t)ᴴ := by
  have h0 : conj (H 0 0) = H 0 0 := congrArg (fun A : Single => A 0 0) hs
  have h1 : conj (H 0 1) = H 1 0 := congrArg (fun A : Single => A 1 0) hs
  have hi := congrArg Complex.im h0
  simp only [Complex.conj_im] at hi
  let a := (H 0 0).re
  have ha : H 0 0 = (a:ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have h2 : H 1 1 = -(a:ℂ) := by
    simp only [Matrix.trace,Fin.sum_univ_two,diag_apply,ha] at ht
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have h : a^2 + (-b)^2 = 1 := by
    have h := congrArg (fun A : Single => A 0 0) hu.right
    change (H * Hᴴ) 0 0 = (1 : Single) 0 0 at h
    rw [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,conjTranspose_apply,
      Complex.star_def,mul_comm (H 0 0),mul_comm (H 0 1),
      ← Complex.normSq_eq_conj_mul_self,← Complex.normSq_eq_conj_mul_self,
      ← Complex.sq_norm,← Complex.sq_norm,ha,hb,norm_mul,norm_mul,η.property,one_apply_eq] at h
    have e := congrArg Complex.re h
    simpa [Complex.norm_real,Real.norm_eq_abs,sq_abs,← Complex.ofReal_pow] using e
  obtain ⟨t,ht⟩ := Rotation.circle_root ⟨(a:ℂ)+(-b:ℝ)*Complex.I,realCircle _ _ h⟩
  refine ⟨t,?_⟩
  rw [axis_form,ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,← h1,hb,h2]

theorem moved {U : Single} (hu : U ∈ SU B) (u : Circle) (η : Circle) (b : ℝ)
    (hb : (U * eqAxis u * Uᴴ) 0 1 = η.val*η.val*(b:ℂ)) :
    ∃ t : Circle, U * eqAxis u * Uᴴ = basis η t * pauliZ * (basis η t)ᴴ := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hu
  have eu : Un U := hu.1
  have hs : (eqAxis u)ᴴ = eqAxis u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eqAxis,Complex.star_def]
  have he : Un (eqAxis u) := by
    rw [Un,hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eqAxis,Matrix.mul_apply,Fin.sum_univ_two,conj_unit,mul_comm u.val]
  apply polar_entry _ ((eu.mul he).mul eu.adj) _ η b hb
  · simp [hs,Matrix.mul_assoc]
  · rw [trace_mul_comm,← Matrix.mul_assoc,hu.1,Matrix.one_mul]
    simp [eqAxis,Matrix.trace,Fin.sum_univ_two]

theorem free {U : Single} (hu : U ∈ SU B) (u : Circle) :
    ∃ η t : Circle, U * eqAxis u * Uᴴ = basis η t * pauliZ * (basis η t)ᴴ := by
  let a := (U * eqAxis u * Uᴴ) 0 1
  obtain ⟨η,hη⟩ := Rotation.circle_root (argument a)
  exact ⟨η,moved hu u η ‖a‖ (by rw [hη,recover_argument])⟩

theorem solve (a b : ℂ) : ∃ (u : Circle) (c : ℝ), a * conj u.val + b * u.val = (c : ℂ) := by
  obtain ⟨x,y,h,e⟩ := Junction.circle_choice (a.im+b.im) (b.re-a.re)
  let u : Circle := ⟨x+y*Complex.I,realCircle x y h⟩
  exact ⟨u,(a * conj u.val + b * u.val).re,Complex.ext rfl (by simp [u]; linarith)⟩

theorem fixed {U : Single} (hu : U ∈ SU B) (η : Circle) :
    ∃ u t : Circle, U * eqAxis u * Uᴴ = basis η t * pauliZ * (basis η t)ᴴ := by
  let a := U 0 0 * conj (U 1 1)
  let b := U 0 1 * conj (U 1 0)
  let z := times η η
  obtain ⟨u,c,h⟩ := solve (conj z.val*a) (conj z.val*b)
  refine ⟨u,moved hu u η c ?_⟩
  change _ = z.val * (c:ℂ)
  have hz : z.val * conj z.val = 1 := (mul_comm _ _).trans (conj_unit _)
  rw [← h,mul_add,← mul_assoc,← mul_assoc,hz,one_mul,← mul_assoc,← mul_assoc,hz,one_mul]
  simp [eqAxis,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,a,b]
  ring

end SU8.AxisPlane
