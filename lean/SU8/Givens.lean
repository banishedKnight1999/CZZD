import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Appendix C. Exact two-row elimination and verification

All complex equalities below retain the scalar phase.  The weighted formulas
hold for arbitrary complex row entries, in particular for Gaussian integers.
-/
namespace SU8.Givens
open scoped ComplexConjugate Matrix
open Complex

/-- The squared, unnormalized pivot in (C.3). -/
def delta (a b : ℂ) (u v : ℝ) : ℝ :=
  v * normSq a + u * normSq b

/-- Row-wise Givens rotation, with the full phase fixed by its first row. -/
def block (A B : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj A, conj B; -B, A]

noncomputable def givens (a b : ℂ) (u v : ℝ) :=
  block (a * ↑(Real.sqrt v) / ↑(Real.sqrt (delta a b u v)))
        (b * ↑(Real.sqrt u) / ↑(Real.sqrt (delta a b u v)))

theorem delta_pos {a b : ℂ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < delta a b u v := by
  unfold delta
  rcases hab with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos hv (normSq_pos.mpr h))
      (mul_nonneg hu.le (normSq_nonneg b))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hv.le (normSq_nonneg a))
      (mul_pos hu (normSq_pos.mpr h))

private theorem block_SU (A B : ℂ) (h : normSq A + normSq B = 1) :
    (block A B).det = 1 ∧ (block A B)ᴴ * block A B = 1 := by
  have hh : conj A * A + conj B * B = 1 := by
    rw [← normSq_eq_conj_mul_self, ← normSq_eq_conj_mul_self, ← ofReal_add, h, ofReal_one]
  constructor
  · rw [block, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add, hh]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, block, Complex.star_def]
    all_goals first | ring1 | (convert hh using 1; ring)

/-- (C.3) is in SU(2), including the case where exactly one pivot entry is zero. -/
theorem givens_SU {a b : ℂ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hab : a ≠ 0 ∨ b ≠ 0) :
    (givens a b u v).det = 1 ∧ (givens a b u v)ᴴ * givens a b u v = 1 := by
  have hd := delta_pos hu hv hab
  apply block_SU
  simp only [normSq_div, normSq_mul, normSq_ofReal, Real.mul_self_sqrt hu.le,
    Real.mul_self_sqrt hv.le, Real.mul_self_sqrt hd.le]
  rw [← add_div, mul_comm _ v, mul_comm _ u]
  exact div_self hd.ne'


/-- One column of the two updated row directions, with all normalizing factors. -/
theorem updated_rows {a b : ℂ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hab : a ≠ 0 ∨ b ≠ 0) (R L : ℂ) :
    givens a b u v *ᵥ ![R / ↑(Real.sqrt u), L / ↑(Real.sqrt v)] =
    ![((v : ℂ) * conj a * R + (u : ℂ) * conj b * L) /
         (↑(Real.sqrt u) * ↑(Real.sqrt v) * ↑(Real.sqrt (delta a b u v))),
      (-b * R + a * L) / ↑(Real.sqrt (delta a b u v))] := by
  have hd := delta_pos hu hv hab
  have hU : (↑(Real.sqrt u) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 hu).ne'
  have hV : (↑(Real.sqrt v) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 hv).ne'
  have hD : (↑(Real.sqrt (delta a b u v)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne'
  funext i
  fin_cases i <;> simp [givens, block, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · field_simp
    have esu : (↑(Real.sqrt u) : ℂ)^2 = ↑u := by rw [← ofReal_pow, Real.sq_sqrt hu.le]
    have esv : (↑(Real.sqrt v) : ℂ)^2 = ↑v := by rw [← ofReal_pow, Real.sq_sqrt hv.le]
    rw [← esu, ← esv]
    ring
  · field_simp
    ring

/-- The active column of (C.3) has a real, strictly positive pivot and an exact zero. -/
theorem positive_pivot {a b : ℂ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hab : a ≠ 0 ∨ b ≠ 0) :
    let p := Real.sqrt (delta a b u v) / (Real.sqrt u * Real.sqrt v)
    0 < p ∧ givens a b u v *ᵥ ![a / ↑(Real.sqrt u), b / ↑(Real.sqrt v)] =
      ![(p : ℂ), 0] := by
  have hd := delta_pos hu hv hab
  have hD : (↑(Real.sqrt (delta a b u v)) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne'
  have hs : (v : ℂ) * conj a * a + (u : ℂ) * conj b * b =
      (↑(Real.sqrt (delta a b u v)) : ℂ)^2 := by
    rw [← ofReal_pow, Real.sq_sqrt hd.le, delta, ofReal_add, ofReal_mul, ofReal_mul,
        normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    ring
  dsimp only
  constructor
  · exact div_pos (Real.sqrt_pos.2 hd) (mul_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 hv))
  · rw [updated_rows hu hv hab, hs, show -b * a + a * b = 0 by ring, zero_div,
        ofReal_div, ofReal_mul, pow_two, mul_div_mul_right _ _ hD]


private theorem orthogonal_combination {ι : Type*} [Fintype ι]
    (R L : ι → ℂ) (h : ∑ i, R i * conj (L i) = 0) (c d : ℂ) :
    ∑ i, normSq (c * R i + d * L i) =
      normSq c * (∑ i, normSq (R i)) + normSq d * (∑ i, normSq (L i)) := by
  have hz : ∑ i, (c * R i * conj (d * L i)).re = 0 := by
    rw [← re_sum]
    have h' : ∑ i, (c * R i * conj (d * L i)) = c * conj d * ∑ i, R i * conj (L i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul]
      ring
    rw [h', h, mul_zero, zero_re]
  simp only [normSq_add, normSq_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hz, mul_zero, add_zero]

/-- Squared row norms before the positive gcd reduction following (C.3). -/
theorem direction_norms {ι : Type*} [Fintype ι]
    (R L : ι → ℂ) (a b : ℂ) (u v : ℝ)
    (h : ∑ i, R i * conj (L i) = 0)
    (hR : ∑ i, normSq (R i) = u) (hL : ∑ i, normSq (L i) = v) :
    (∑ i, normSq ((v : ℂ) * conj a * R i + (u : ℂ) * conj b * L i)) =
        u * v * delta a b u v ∧
    (∑ i, normSq (-b * R i + a * L i)) = delta a b u v := by
  constructor
  · rw [orthogonal_combination R L h, hR, hL]
    simp only [normSq_mul, normSq_conj, normSq_ofReal, delta]
    ring
  · rw [orthogonal_combination R L h, hR, hL, normSq_neg, delta]
    ring

/-- Unnormalized quaternion in the convention wI+i(xX+yY+zZ). -/
def quat (w x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑w + ↑z * I, ↑y + ↑x * I; -↑y + ↑x * I, ↑w - ↑z * I]

/-- (C.4), including the common normalizing denominator. -/
theorem adjoint_quaternion (a b : ℂ) (u v : ℝ) :
    (givens a b u v)ᴴ =
      ((Real.sqrt (delta a b u v) : ℂ)⁻¹) •
        quat (a.re * Real.sqrt v) (b.im * Real.sqrt u)
          (-b.re * Real.sqrt u) (a.im * Real.sqrt v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [givens, block, quat, Complex.star_def, div_eq_mul_inv] <;>
    apply Complex.ext <;> simp <;> ring

/-- Reordering basis labels exchanges the rows and columns and negates y and z. -/
theorem reverse_labels (w x y z : ℝ) :
    !![0, (1 : ℂ); 1, 0] * quat w x y z * !![0, 1; 1, 0] = quat w x (-y) (-z) := by
  simp [quat, Matrix.mul_fin_two, sub_eq_add_neg]


/-- (C.5), componentwise. R,S,U,V stand for the positive square roots
of r,s,H₁,H₂.  The shared normalization of the quaternion is omitted. -/
theorem forward_directions (f g L₁ L₂ : ℂ) (R S U V : ℝ)
    (hU : 0 < U) (hV : 0 < V) :
    let c : ℂ := ↑R * ↑S * ↑U * ↑V
    let A := f * (R : ℂ)
    let B := g * (S : ℂ)
    ((S : ℂ) * (U : ℂ)^2 * (V : ℂ)) * (A * (L₁ / ↑U) + B * (L₂ / ↑V)) =
         c * f * L₁ + (S : ℂ)^2 * (U : ℂ)^2 * g * L₂ ∧
    ((R : ℂ) * (U : ℂ)^2 * (V : ℂ)) * (-conj B * (L₁ / ↑U) + conj A * (L₂ / ↑V)) =
         -c * conj g * L₁ + (R : ℂ)^2 * (U : ℂ)^2 * conj f * L₂ := by
  have hu : (↑U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
  have hv : (↑V : ℂ) ≠ 0 := ofReal_ne_zero.mpr hV.ne'
  simp only [map_mul, conj_ofReal]
  constructor <;> field_simp <;> ring

/-- The checker radical is exact after two positive gcd reductions. The
two height equations express the unreduced norms from direction_norms. -/
theorem checker_radical (r s u v d H₁ H₂ g₁ g₂ : ℕ)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hrs : r*s = u*v)
    (h₁ : H₁ * g₁^2 = u*v*d) (h₂ : H₂ * g₂^2 = d) :
    ∃ c : ℕ, c^2 = r*s*H₁*H₂ := by
  have he : (r*s*H₁*H₂) * (g₁*g₂)^2 = (u*v*d)^2 := by
    calc
      _ = (r*s) * (H₁*g₁^2) * (H₂*g₂^2) := by ring
      _ = _ := by rw [hrs,h₁,h₂]; ring
  have hdiv : g₁*g₂ ∣ u*v*d :=
    (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
      ⟨r*s*H₁*H₂, he.symm.trans (mul_comm _ _)⟩
  obtain ⟨c, hc⟩ := hdiv
  refine ⟨c, Nat.eq_of_mul_eq_mul_right (pow_pos (mul_pos hg₁ hg₂) 2) ?_⟩
  rw [he, hc]
  ring


/-- The 2-by-2 contribution to the real trace in (C.11). -/
theorem trace_coordinates (w x y z : ℝ) (a b c d : ℂ) :
    let Q := quat w x y z
    (a * conj (Q 0 0) + b * conj (Q 0 1) + c * conj (Q 1 0) + d * conj (Q 1 1)).re =
      w * (a + d).re + x * (b + c).im + y * (b - c).re + z * (a - d).im := by
  simp [quat]
  ring

/-- Four independently floored terms lose less than four units. -/
theorem trace_floor (t : Fin 4 → ℝ) :
    0 ≤ (∑ i, t i) - (∑ i, (⌊t i⌋ : ℝ)) ∧
    (∑ i, t i) - (∑ i, (⌊t i⌋ : ℝ)) < 4 := by
  constructor
  · exact sub_nonneg.mpr (Finset.sum_le_sum fun i _ => Int.floor_le (t i))
  · rw [← Finset.sum_sub_distrib]
    calc
      _ < ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => by linarith [Int.lt_floor_add_one (t i)])
      _ = _ := by simp

/-- (C.12) on flattened entries. The only norm datum for the exact factor
is the squared Frobenius norm 8. The trace error is specified before scaling. -/
theorem trace_identity {ι : Type*} [Fintype ι] (M F : ι → ℂ)
    (b L s γ : ℝ) (hb : 0 < b) (hF : (∑ i, normSq (F i)) = 8)
    (hγ : γ = (∑ i, (M i * conj (F i)).re) * L^2 - s) :
    ((∑ i, normSq (M i)) + 8*b^2)*L^2 - 2*b*s =
      b^2*L^2 * (∑ i, normSq (M i / (b : ℂ) - F i)) + 2*b*γ := by
  have h : b^2 * (∑ i, normSq (M i / (b : ℂ) - F i)) =
      (∑ i, normSq (M i)) + b^2 * (∑ i, normSq (F i)) -
         (2*b) * (∑ i, (M i * conj (F i)).re) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hs : (b:ℂ) * (M i / (b:ℂ) - F i) = M i - (b:ℂ) * F i := by
      rw [mul_sub, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hb.ne')]
    have hn : normSq (b:ℂ) = b^2 := by rw [normSq_ofReal,pow_two]
    rw [← hn, ← normSq_mul, hs, normSq_sub, normSq_mul, map_mul,
      conj_ofReal, mul_left_comm (M i), Complex.mul_re, ofReal_re, ofReal_im]
    ring
  rw [hF] at h
  rw [hγ, mul_comm (b^2) (L^2), mul_assoc (L^2), h]
  ring


/-- (C.13) with an actual integer ceiling. x is the distance from the reconstructed
matrix to F. e is the distance from the decoded frame to F. -/
theorem certificate_envelope (b L x e a z γ : ℝ)
    (hb : 1 ≤ b) (hL : 0 < L) (hx : 0 ≤ x)
    (h1 : e ≤ x + a) (h2 : x ≤ e + a)
    (hg : 0 ≤ γ) (hg' : γ < 4)
    (hz : z = b^2*L^2*x^2 + 2*b*γ) :
    let E := a + (⌈Real.sqrt z⌉ : ℝ)/(b*L)
    e ≤ E ∧ E ≤ e + 2*a + (Real.sqrt 8 + 1)/L := by
  have bp : 0 < b := by linarith
  have hp := mul_pos bp hL
  have hbx := mul_nonneg hp.le hx
  have hlo : (b*L*x)^2 ≤ z := by
    rw [hz]
    nlinarith [mul_nonneg bp.le hg]
  have hz0 : 0 ≤ z := le_trans (sq_nonneg _) hlo
  have hs : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hbs := mul_nonneg bp.le hs
  have hup : Real.sqrt z ≤ b*L*x + b*Real.sqrt 8 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg hbx hbs, ?_⟩
    have h₈ : (b*Real.sqrt 8)^2 = b^2 * 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
    have hterm : 2*b*γ ≤ b^2*8 := by
      nlinarith [mul_le_mul_of_nonneg_left hg'.le bp.le,
                 mul_le_mul_of_nonneg_left hb bp.le]
    rw [hz, add_sq, h₈]
    nlinarith [mul_nonneg hbx hbs]
  have hfloor : x ≤ (⌈Real.sqrt z⌉ : ℝ)/(b*L) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact le_trans ((Real.le_sqrt hbx hz0).mpr hlo) (Int.le_ceil _)
  have hceil : (⌈Real.sqrt z⌉ : ℝ)/(b*L) ≤ x + (Real.sqrt 8 + 1)/L := by
    rw [div_le_iff₀ hp]
    have eq : (x + (Real.sqrt 8 + 1)/L) * (b*L) =
        b*L*x + b*Real.sqrt 8 + b := by field_simp; ring
    rw [eq]
    linarith [Int.ceil_lt_add_one (Real.sqrt z)]
  dsimp only
  constructor <;> linarith

/-- The constants in (C.10), (C.13) using η_P = η/64 and 1/L = η/2^32. -/
theorem local_budget (η e a E : ℝ) (hη : 0 < η)
    (hframe : e ≤ (0.26181 + 64/2^22)*(η/64))
    (ha : a ≤ 540*(η/2^32))
    (hE : E ≤ e + 2*a + (Real.sqrt 8 + 1)*(η/2^32)) :
    e < 0.26183*(η/64) ∧ E < 0.26185*(η/64) := by
  have hs : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr (by norm_num)
  have h8 := mul_le_mul_of_nonneg_right hs hη.le
  constructor <;> linarith


section Products
variable {n : Type*} [Fintype n]

/-- Frobenius norm, in the trace presentation used for unitary invariance. -/
noncomputable def fro (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt (Aᴴ * A).trace.re

theorem fro_coordinates (A : Matrix n n ℂ) :
    fro A = Real.sqrt (∑ p : n × n, ‖A p.2 p.1‖^2) := by
  simp only [fro, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, ← normSq_eq_conj_mul_self,
    re_sum, ofReal_re, Fintype.sum_prod_type, Complex.sq_norm]

theorem fro_triangle (A B : Matrix n n ℂ) :
    fro (A + B) ≤ fro A + fro B := by
  rw [fro_coordinates, fro_coordinates, fro_coordinates, Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  let f : n × n → ℝ := fun p => ‖A p.2 p.1‖
  let g : n × n → ℝ := fun p => ‖B p.2 p.1‖
  have hf : 0 ≤ ∑ p, f p ^ 2 :=
    Finset.sum_nonneg (fun p _ => sq_nonneg _)
  have hg : 0 ≤ ∑ p, g p ^ 2 :=
    Finset.sum_nonneg (fun p _ => sq_nonneg _)
  calc
    _ ≤ ∑ p, (f p + g p)^2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [Matrix.add_apply]
      exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (norm_add_le _ _)
    _ = (∑ p, f p ^ 2) + 2 * (∑ p, f p * g p) + (∑ p, g p ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ (Real.sqrt (∑ p, f p^2) + Real.sqrt (∑ p, g p^2))^2 := by
      rw [add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
      linarith [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g]

variable [DecidableEq n]

theorem fro_left (U A : Matrix n n ℂ) (h : Uᴴ * U = 1) :
    fro (U * A) = fro A := by
  rw [fro, fro, Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc Aᴴ Uᴴ, h, mul_one]

theorem fro_right (A U : Matrix n n ℂ) (h : U * Uᴴ = 1) :
    fro (A * U) = fro A := by
  rw [fro, fro, Matrix.conjTranspose_mul, ← mul_assoc, Matrix.trace_mul_cycle, 
    ← mul_assoc U Uᴴ, h, one_mul]

/-- Products act from right to left. -/
noncomputable def frames (A : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => A k * frames A k

private theorem frames_right_unitary (V : ℕ → Matrix n n ℂ) (k : ℕ)
    (hV : ∀ i < k, V i * (V i)ᴴ = 1) :
    frames V k * (frames V k)ᴴ = 1 := by
  induction k with
  | zero => simp [frames]
  | succ k ih =>
    have h := ih (fun i hi => hV i (Nat.lt_succ_of_lt hi))
    rw [frames, Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc (V k) (frames V k),
        h, mul_one, hV k (Nat.lt_succ_self k)]

/-- Telescoping on the actual matrix products, with no commutativity assumption. -/
theorem product_error (U V : ℕ → Matrix n n ℂ) (k : ℕ)
    (hU : ∀ i < k, (U i)ᴴ * U i = 1)
    (hV : ∀ i < k, V i * (V i)ᴴ = 1) :
    fro (frames U k - frames V k) ≤ ∑ i ∈ Finset.range k, fro (U i - V i) := by
  induction k with
  | zero => simp [frames, fro_coordinates]
  | succ k ih =>
    have hU' : ∀ i < k, (U i)ᴴ * U i = 1 := fun i hi => hU i (Nat.lt_succ_of_lt hi)
    have hV' : ∀ i < k, V i * (V i)ᴴ = 1 := fun i hi => hV i (Nat.lt_succ_of_lt hi)
    have hdiff : frames U (k+1) - frames V (k+1) =
        U k * (frames U k - frames V k) + (U k - V k) * frames V k := by
      rw [frames, frames, mul_sub, sub_mul, sub_add_sub_cancel]
    rw [hdiff, Finset.sum_range_succ]
    apply le_trans (fro_triangle _ _)
    rw [fro_left _ _ (hU k (Nat.lt_succ_self k)),
      fro_right _ _ (frames_right_unitary V k hV')]
    exact add_le_add_right (ih hU' hV') _

/-- (C.14) for every sequence of at most 28 frames, including the empty sequence.
The exact product may be any U-proxy within the stated Frobenius distance. -/
theorem sequence_bound (W F : ℕ → Matrix n n ℂ) (U : Matrix n n ℂ)
    (η : ℝ) (k : ℕ) (hη : 0 < η) (hk : k ≤ 28)
    (hW : ∀ i < k, (W i)ᴴ * W i = 1)
    (hF : ∀ i < k, F i * (F i)ᴴ = 1)
    (hproxy : fro (frames F k - U) ≤ η/4096)
    (hlocal : ∀ i < k, fro (W i - F i) ≤ 0.26185 * (η/64)) :
    fro (frames W k - U) < 0.115 * η := by
  have hsum : (∑ i ∈ Finset.range k, fro (W i - F i)) ≤
      (k : ℝ) * (0.26185 * (η/64)) := by
    simpa using (Finset.sum_le_sum (s := Finset.range k)
      (f := fun i => fro (W i - F i)) (g := fun _ => 0.26185 * (η/64))
      fun i hi => hlocal i (Finset.mem_range.mp hi))
  have hc : (k : ℝ) ≤ 28 := by exact_mod_cast hk
  have ht := fro_triangle (frames W k - frames F k) (frames F k - U)
  rw [sub_add_sub_cancel] at ht
  linarith [product_error W F k hW hF, mul_le_mul_of_nonneg_right hc hη.le]

end Products


/-- The computational labels in the prescribed (three-bit) Gray order. -/
def gray : Fin 8 → Fin 8 := ![0,1,3,2,6,7,5,4]

theorem gray_hamiltonian :
    (∀ i j : Fin 8, gray i = gray j → i = j) ∧
    (∀ j : Fin 8, ∃ i : Fin 8, gray i = j) ∧
    (∀ i : Fin 7, ∃ k : Fin 3, ((gray i.castSucc).val ^^^ (gray i.succ).val)
        = (2:ℕ)^k.val) := by decide

/-- Maximum number of adjacent eliminations when a zero pair can be skipped. -/
theorem merge_count (count : ℕ → ℕ) (h : ∀ k < 7, count k ≤ 7-k) :
    ∑ k ∈ Finset.range 7, count k ≤ 28 := by
  calc
    _ ≤ ∑ k ∈ Finset.range 7, (7-k) := Finset.sum_le_sum fun k hk => h k (Finset.mem_range.mp hk)
    _ = 28 := by decide

/-- Resource arithmetic under the per-frame cost table in Appendix C. -/
theorem resource_table (k : ℕ) (hk : k ≤ 28) :
    k * 8 ≤ 224 ∧ k * (2+3+4+4+63+5) ≤ 2268 ∧ k*45 ≤ 1260 ∧
    k*6 ≤ 168 ∧ k*7 ≤ 196 ∧ k*5 ≤ 140 ∧ k*370 ≤ 10360 := by
  omega

end SU8.Givens

