import SU8.Physical
import SU8.Parity
import Mathlib.Tactic.FieldSimp

/-! A single rational chart covers the output circle up to the block swap.
There is no excluded real axis or infinite parameter. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation SU8.Polar SU8.Physical
open scoped ComplexConjugate
noncomputable section
namespace SU8.ParamLine

theorem den_ne (t : ℝ) : (1+(t:ℂ)^2) ≠ 0 := by
  exact_mod_cast (show 1+t^2 ≠ 0 by positivity)

def y (t : ℝ) : S1 := ⟨⟨(1-t^2)/(1+t^2),2*t/(1+t^2)⟩,by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp
  have hd : 1+t^2 ≠ 0 := by positivity
  field_simp
  ring⟩

theorem y_re (t : ℝ) : (y t).val.re = (1-t^2)/(1+t^2) := rfl
theorem y_im (t : ℝ) : (y t).val.im = 2*t/(1+t^2) := rfl

theorem y_expr (t : ℝ) : (y t).val =
    ((1-(t:ℂ)^2)+2*t*Complex.I) / (1+(t:ℂ)^2) := by
  rw [← Complex.re_add_im (y t).val,y_re,y_im]
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem y_val (t : ℝ) : (y t).val = (1+(t:ℂ)*Complex.I)^2 / (1+(t:ℂ)^2) := by
  rw [y_expr]
  congr 1
  linear_combination -(t:ℂ)^2*Complex.I_sq

theorem y_swap {t : ℝ} (ht : t ≠ 0) : (y (-t⁻¹)).val = -(y t).val := by
  have h : 1+t^2 ≠ 0 := by positivity
  apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im,y_re,y_im] <;> field_simp <;> first | (left;ring1) | ring1

theorem out_raw (t : ℝ) : outFrame (y t).val =
    ((1+(t:ℂ)*Complex.I)/(1+(t:ℂ)^2)) • localGate 1 t (-(t:ℂ)) 1 := by
  have hd := den_ne t
  let z := (1+(t:ℂ)*Complex.I)/(1+(t:ℂ)^2)
  have hc : cY (y t).val = z := by
    rw [cY,y_expr]
    unfold z
    field_simp
    ring
  have hs : sY (y t).val = z * t := by
    rw [sY,y_expr]
    unfold z
    field_simp
    linear_combination -2*((t:ℂ)^3+t)*Complex.I_sq
  change outFrame (y t).val = z • _
  simp only [outFrame,localGate,hc,hs,fromBlocks_smul,smul_smul,mul_one,mul_neg]


theorem norm_axis (z : S1) : z.val.re^2 + z.val.im^2 = 1 := by
  rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm,z.property,one_pow]

theorem upper_chart (z : S1) (him : 0 < z.val.im) :
    ∃ t : ℝ, 0 ≤ t ∧ (y t).val = z.val := by
  have hz := norm_axis z
  have hp : 0 < 1 + z.val.re := by
    nlinarith [sq_pos_of_pos him]
  let t := z.val.im/(1+z.val.re)
  have ht : t * (1+z.val.re) = z.val.im := div_mul_cancel₀ _ hp.ne'
  have ht2 : (1+z.val.re)*t^2 = 1-z.val.re := by
    apply mul_left_cancel₀ hp.ne'
    rw [show (1+z.val.re)*((1+z.val.re)*t^2) = (t*(1+z.val.re))^2 by ring,ht]
    linarith
  have ht3 : (1+z.val.re)*(1+t^2) = 2 := by linarith
  have hd : 1+t^2 ≠ 0 := by positivity
  refine ⟨t,(div_pos him hp).le,?_⟩
  apply Complex.ext
  · rw [y_re,div_eq_iff hd]
    linarith
  · rw [y_im,div_eq_iff hd,← ht,mul_assoc,ht3,mul_comm]

/-- The endpoints represent a single unoriented axis. Zero maps to +Z. -/
theorem chart (z : S1) :
    ∃ t : ℝ, 0 ≤ t ∧ ((y t).val = z.val ∨ (y t).val = -z.val) := by
  rcases lt_trichotomy 0 z.val.im with hp|hz|hn
  · obtain ⟨t,ht,he⟩ := upper_chart z hp
    exact ⟨t,ht,Or.inl he⟩
  · have h := norm_axis z
    rw [← hz] at h
    have hm : (z.val.re-1)*(z.val.re+1)=0 := by linarith
    refine ⟨0,le_rfl,?_⟩
    rcases mul_eq_zero.mp hm with h1|h1
    · left
      apply Complex.ext <;> simp [y_re,y_im,← hz,show z.val.re = 1 by linarith]
    · right
      apply Complex.ext <;> simp [y_re,y_im,← hz,show z.val.re = -1 by linarith]
  · let w : S1 := ⟨-z.val,by simp [z.property]⟩
    have hw : 0 < w.val.im := by simpa [w] using hn
    obtain ⟨t,ht,he⟩ := upper_chart w hw
    exact ⟨t,ht,Or.inr he⟩

theorem axis_chart (p : Axes) :
    ∃ t : ℝ, 0 ≤ t ∧ ((p.1,y t) = p ∨ (p.1,y t) = revY p) := by
  obtain ⟨t,ht,ha|hb⟩ := chart p.2
  · exact ⟨t,ht,Or.inl (Prod.ext rfl (Subtype.ext ha))⟩
  · exact ⟨t,ht,Or.inr (Prod.ext rfl (Subtype.ext hb))⟩

theorem trace_swap {U : M8} (hu : Un U) (p : Axes) :
    (J U p).trace = -(H U p).trace := by
  obtain ⟨R,hr⟩ := has_relative (rotated_unit hu p)
    ((obs_rotated U p).trans (blocks U p))
  have he := congrArg (fun X => trace (X * Rᴴ)) hr.2.2
  dsimp only at he
  rw [Matrix.mul_assoc,hr.1.right,Matrix.mul_one,neg_mul,trace_neg,trace_mul_cycle,
    show Rᴴ * R = 1 from hr.1, Matrix.one_mul] at he
  exact he

theorem balanced_flip {U : M8} (hu : Un U) (p : Axes) :
    Balanced U (revY p) ↔ Balanced U p := by
  have h := trace_cube_swap (rotated_unit hu p)
    ((obs_rotated U p).trans (blocks U p))
  simp only [SU8.Physical.Balanced,(flip_y U p).1,trace_swap hu p,h,neg_eq_zero]

theorem pass_reverse (E : Triple) (T : M4) : Pass E (-Tᴴ) ↔ Pass E T := by
  simp [Pass,reverse_squared,(reverse_parameters T).2,P₀,P₁,reverse_coefficients]

theorem pass_flip (U : M8) (E : Triple) (p : Axes) :
    Pass E (K U (revY p)) ↔ Pass E (K U p) := by
  rw [(flip_y U p).2.2,pass_reverse]


theorem pass_scale (E : Triple) (T : M4) {a : ℝ} (ha : 0 < a) :
    Pass E ((a:ℂ) • T) ↔ Pass E T := by
  rw [Pass,Pass,squared_smul,P₀_smul,P₁_smul,q_smul,
    mul_mul_mul_comm (a^36) (P₀ E T) (a^34) (P₁ E T)]
  have h₀ : a^72 ≠ 0 := by positivity
  have h₁ : 0 < a^36 * a^34 := by positivity
  have h₂ : 0 < a^4 := by positivity
  have he (z : ℝ) : a^36 * a^34 * z ≤ 0 ↔ z ≤ 0 := by
    rw [← not_lt,mul_pos_iff_of_pos_left h₁,not_lt]
  simp only [mul_eq_zero,h₀,false_or,he,mul_pos_iff_of_pos_left h₂]

/-- The squared eliminant is attained in the chart even at singular data. -/
theorem global {U : M8} (hu : Un U) (E : Triple) :
    ∃ (t : ℝ) (x : S2), 0 ≤ t ∧ Balanced U (x,y t) ∧ squared E (K U (x,y t)) = 0 ∧
      ((K U (x,y t)).det ≠ 0 → Pass E (K U (x,y t))) := by
  obtain ⟨p,hb,hz,hr⟩ := SU8.Physical.global U hu E (fun _ => 1) (fun _ => one_pos)
  have hz' : squared E (K U p) = 0 := by simpa using hz
  have hr' : (K U p).det ≠ 0 → Pass E (K U p) := fun h => by simpa using (hr h).1
  obtain ⟨t,ht,he|he⟩ := axis_chart p
  · refine ⟨t,p.1,ht,?_⟩
    rw [he]
    exact ⟨hb,hz',hr'⟩
  · refine ⟨t,p.1,ht,?_⟩
    rw [he,balanced_flip hu,pass_flip,(flip_y U p).2.2,reverse_squared]
    refine ⟨hb,hz',fun h => hr' (fun h0 => h ?_)⟩
    rw [det_neg,det_conjTranspose,h0]
    simp

theorem success {U : M8} (hu : Un U) (reg : Regular U) (E : Triple) :
    ∃ (t : ℝ) (x : S2), 0 ≤ t ∧ Balanced U (x,y t) ∧ Pass E (K U (x,y t)) := by
  obtain ⟨t,x,ht,hb,_,hr⟩ := global hu E
  exact ⟨t,x,ht,hb,hr (reg _ hb)⟩

theorem success_scaled {U : M8} (hu : Un U) (reg : Regular U) (E : Triple) :
    ∃ (t : ℝ) (x : S2), 0 ≤ t ∧ Balanced U (x,y t) ∧
      ∀ a : ℝ, 0 < a → Pass E ((a:ℂ) • K U (x,y t)) := by
  obtain ⟨t,x,ht,hb,hp⟩ := success hu reg E
  exact ⟨t,x,ht,hb,fun _ ha => (pass_scale E _ ha).mpr hp⟩


/-- The positive cosine representative of the half angle. -/
def half (t : ℝ) : S1 := ⟨⟨1 / Real.sqrt (1+t^2),t / Real.sqrt (1+t^2)⟩,by
  have h : 0 < 1+t^2 := by positivity
  have hd : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp
  field_simp
  nlinarith [Real.sq_sqrt h.le]⟩

theorem half_val (t : ℝ) : (half t).val =
    (1+(t:ℂ)*Complex.I) / (Real.sqrt (1+t^2) : ℂ) := by
  rw [← Complex.re_add_im (half t).val]
  simp only [half,Complex.ofReal_div,Complex.ofReal_one]
  ring

theorem half_sq (t : ℝ) : (half t).val^2 = (y t).val := by
  have h : (Real.sqrt (1+t^2) : ℂ)^2 = 1+(t:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
  rw [half_val,div_pow,h,y_val]

theorem half_roll (t : ℝ) : roll (half t) =
    ((Real.sqrt (1+t^2) : ℂ)⁻¹) • localGate 1 t (-(t:ℂ)) 1 := by
  simp only [roll,half,localGate,fromBlocks_smul,smul_smul,Complex.ofReal_div,
    Complex.ofReal_one,div_eq_inv_mul,mul_one,mul_neg,Complex.ofReal_inv,Complex.ofReal_mul]

theorem out_real (t : ℝ) : outFrame (y t).val = (half t).val • roll (half t) := by
  have h : (Real.sqrt (1+t^2) : ℂ)^2 = 1+(t:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1+t^2 by positivity)
  rw [out_raw,half_val,half_roll,smul_smul,← h,pow_two,div_mul_eq_div_div,div_eq_mul_inv
    ((1:ℂ)+t*Complex.I) (Real.sqrt (1+t^2) : ℂ),div_eq_mul_inv]


/-- The accepted point in the nonnegative chart yields a real output frame.
For every positive rescaling, the recovered relative factor is its polar
factor. Moving the scalar phase to the two right blocks preserves it. -/
theorem reconstruct_real {U : M8} (hu : Un U) (E : Triple) (t : ℝ) (x : S2)
    (hb : Balanced U (x,y t)) {a : ℝ} (ha : 0 < a)
    (hp : Pass E ((a:ℂ) • K U (x,y t))) :
    ∃ (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = (roll (half t))ᴴ * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame x)ᴴ ∧
      u.a+u.d = Real.pi/2 ∧ u.b+u.c = Real.pi/2 ∧
      B*Aᴴ = polar ((a:ℂ) • K U (x,y t)) ∧ F E (B*Aᴴ) = 0 := by
  obtain ⟨u,A,B,P,Q,hA,hB,hP,hQ,hf,hm,hn,hr,hz⟩ :=
    SU8.Physical.reconstruct hu E hb ha hp
  let z := conj (half t).val
  refine ⟨u,A,B,z • P,z • Q,hA,hB,phase_unit _ hP,phase_unit _ hQ,?_,hm,hn,hr,hz⟩
  have hd : diag2 (z • P) (z • Q) = z • diag2 P Q := by
    simp [diag2,fromBlocks_smul]
  change U = (outFrame (y t).val)ᴴ *
    (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame x)ᴴ at hf
  rw [out_real,conjTranspose_smul,Complex.star_def,Matrix.smul_mul] at hf
  rw [hd,Matrix.mul_smul,Matrix.mul_smul]
  exact hf

end SU8.ParamLine
