import SU8.Polar

/-! Exact covariance of the two reduced determinant coefficients and the
squared marker, valid for all real scalars and both signs of q. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global
open scoped ComplexConjugate
noncomputable section
namespace SU8.Polar

theorem trace_cube_rel {H K J R : M4} (hr : Rel H K J R) :
    (J^3).trace = -(H^3).trace := by
  have h : J^3 * R = -(R * H^3) := by
    rw [pow_succ,pow_two,pow_succ,pow_two,Matrix.mul_assoc,hr.2.2,mul_neg,
      ← Matrix.mul_assoc,Matrix.mul_assoc J J R,hr.2.2,mul_neg,← Matrix.mul_assoc,
      hr.2.2,neg_mul,neg_neg]
    simp only [neg_mul,Matrix.mul_assoc]
  have he := congrArg (fun X => trace (X * Rᴴ)) h
  dsimp only at he
  rw [Matrix.mul_assoc,hr.1.right,Matrix.mul_one,neg_mul,trace_neg,trace_mul_cycle,
    show Rᴴ * R = 1 from hr.1,Matrix.one_mul] at he
  exact he

theorem trace_cube_swap {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) : (J^3).trace = -(H^3).trace := by
  obtain ⟨_,hr⟩ := has_relative hu ho
  exact trace_cube_rel hr

theorem trace_cube_smul (H : M4) (a : ℂ) :
    ((a • H)^3).trace = a^3 * (H^3).trace := by
  rw [smul_pow,trace_smul,smul_eq_mul]

theorem D_smul (K : M4) (a : ℝ) : D ((a : ℂ) • K) = (a : ℂ)^2 • D K := by
  rw [D,D,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

theorem s_smul (K : M4) (a : ℝ) : s ((a : ℂ) • K) = a^2 * s K := by
  rw [s,s,D_smul,trace_smul,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  ring

theorem q_smul (K : M4) (a : ℝ) : q ((a : ℂ) • K) = a^4 * q K := by
  rw [q,q,s_smul,D_smul,smul_pow,trace_smul,smul_eq_mul,← pow_mul,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul]
  ring

theorem L_smul (K : M4) (a r : ℝ) :
    L ((a : ℂ) • K) (a^2*r) = (a : ℂ)^3 • L K r := by
  rw [L,L,s_smul,D_smul,← mul_add,Complex.ofReal_mul,Complex.ofReal_pow,
    MulAction.mul_smul,← smul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show (a : ℂ) * a^2 = a^3 by ring]

namespace Pair
theorem bil_smul (E : Triple) (X Y : M4) (a b : ℂ) :
    bil E (a • X) (b • Y) = (a*b) • bil E X Y := by
  ext i j
  simp only [bil,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    Matrix.smul_apply,smul_eq_mul]
  ring

def sc {n : ℕ} (i j : ℕ) (a : ℝ) (X : CM n × CM n) : CM n × CM n :=
  ((a : ℂ)^i • X.1,(a : ℂ)^j • X.2)

theorem compress_sc (E : Triple) (a b : ℝ) (X Y : M4) :
    compress E (a^4*b) ((a : ℂ)^3 • X,(a : ℂ) • Y) =
      sc 6 4 a (compress E b (X,Y)) := by
  simp only [compress,sc,bil_smul,Complex.ofReal_mul,Complex.ofReal_pow,smul_add,smul_smul]
  rw [show (a:ℂ)^3*a^3 = a^6 by ring,
    show (a:ℂ)^4*(b:ℂ)*(a*a) = a^6*b by ring,
    show (a:ℂ)^3*a = a^4 by ring,show (a:ℂ)*a^3 = a^4 by ring]

theorem adj_sc (a : ℝ) (i j : ℕ) (X : M3 × M3) :
    adj (sc i j a X) = sc i j a (adj X) := by
  simp [adj,sc,conjTranspose_smul,Complex.star_def]

theorem mul_sc (a b : ℝ) (X Y : M3 × M3) :
    mul (a^4*b) (sc 6 4 a X) (sc 6 4 a Y) = sc 12 10 a (mul b X Y) := by
  simp only [mul,sc,Complex.ofReal_mul,Complex.ofReal_pow,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,smul_add]
  rw [show (a:ℂ)^6*a^6 = a^12 by ring,
    show (a:ℂ)^4*(b:ℂ)*(a^4*a^4) = a^12*b by ring,
    show (a:ℂ)^6*a^4 = a^10 by ring,show (a:ℂ)^4*a^6 = a^10 by ring]

def scale (i j : ℕ) (a : ℝ) (x : ℝ × ℝ) := (a^i*x.1, a^j*x.2)

theorem gram_sc (a b : ℝ) (X : M3 × M3) (i j : Fin 3) :
    gram (a^4*b) (sc 6 4 a X) i j = scale 12 10 a (gram b X i j) := by
  rw [gram,adj_sc,mul_sc,mul_sc,gram]
  simp only [entry,sc,scale,Prod.fst_sub,Prod.snd_sub,← smul_sub,
    Matrix.smul_apply,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]


theorem times_first (a b : ℝ) (x y : ℝ × ℝ) :
    times (a^4*b) (scale 12 10 a x) (scale 12 10 a y) =
      scale 24 22 a (times b x y) := by
  ext <;> simp only [times,scale] <;> ring

theorem times_second (a b : ℝ) (x y : ℝ × ℝ) :
    times (a^4*b) (scale 24 22 a x) (scale 12 10 a y) =
      scale 36 34 a (times b x y) := by
  ext <;> simp only [times,scale] <;> ring

theorem scale_add (a : ℝ) (x y : ℝ × ℝ) :
    scale 36 34 a x + scale 36 34 a y = scale 36 34 a (x+y) := by
  ext <;> simp [scale,mul_add]

theorem scale_sub (a : ℝ) (x y : ℝ × ℝ) :
    scale 36 34 a x - scale 36 34 a y = scale 36 34 a (x-y) := by
  ext <;> simp [scale,mul_sub]

theorem det_sc (a b : ℝ) (X : M3 × M3) :
    determinant (a^4*b) (gram (a^4*b) (sc 6 4 a X)) =
      scale 36 34 a (determinant b (gram b X)) := by
  simp only [determinant,gram_sc,times_first,times_second,scale_add,scale_sub]

end Pair

theorem reduced_smul (E : Triple) (K : M4) (a : ℝ) :
    reduced E ((a : ℂ) • K) = Pair.scale 36 34 a (reduced E K) := by
  have h := L_smul K a 0
  rw [mul_zero] at h
  rw [reduced,reduced,q_smul,h,Pair.compress_sc,Pair.det_sc]

theorem P₀_smul (E : Triple) (K : M4) (a : ℝ) :
    P₀ E ((a : ℂ) • K) = a^36 * P₀ E K := by rw [P₀,reduced_smul]; rfl

theorem P₁_smul (E : Triple) (K : M4) (a : ℝ) :
    P₁ E ((a : ℂ) • K) = a^34 * P₁ E K := by rw [P₁,reduced_smul]; rfl

theorem squared_smul (E : Triple) (K : M4) (a : ℝ) :
    squared E ((a : ℂ) • K) = a^72 * squared E K := by
  rw [squared,squared,P₀_smul,P₁_smul,q_smul]
  ring

theorem squared_reverse_smul (E : Triple) (K : M4) (a : ℝ) :
    squared E ((a : ℂ) • (-Kᴴ)) = a^72 * squared E K := by
  rw [squared_smul,reverse_squared]

theorem trace_cube_reverse_smul {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (a : ℂ) :
    ((a • J)^3).trace = -((a • H)^3).trace := by
  rw [trace_cube_smul,trace_cube_smul,trace_cube_swap hu ho,mul_neg]

end SU8.Polar

