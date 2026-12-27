import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-! # Local certification in the 63-coordinate maximum norm

Formalizes the contraction and rounding arguments in Proposition 13.1.
The analytic estimates specific to the circuit are kept as explicit hypotheses.
-/

namespace SU8.Box
open Metric Finset
open scoped NNReal
noncomputable section

abbrev V := Fin 63 → ℝ

/-- Banach's theorem on a finite closed cube, using *separate* row bounds.
A global maximum of the sum is allowed, even when the maxima of the
displacement and of the derivative occur on different rows. -/
theorem row_contraction (T : V → V) (c : V) (r : ℝ) (hr : 0 < r)
    (a b : V) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (row : ∀ i, a i + b i < 1)
    (center : ∀ i, dist (T c i) (c i) ≤ a i * r)
    (lip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ∀ i,
        dist (T x i) (T y i) ≤ b i * dist x y) :
    ∃! x : V, x ∈ closedBall c r ∧ T x = x := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hmap : ∀ x ∈ closedBall c r, T x ∈ closedBall c r := by
    intro x hx
    rw [mem_closedBall]
    apply (dist_pi_le_iff hr.le).mpr
    intro i
    calc
      _ ≤ dist (T x i) (T c i) + dist (T c i) (c i) := dist_triangle _ _ _
      _ ≤ b i * dist x c + a i * r := add_le_add (lip x hx c hc i) (center i)
      _ ≤ b i * r + a i * r :=
        add_le_add (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (hb i)) le_rfl
      _ ≤ r := by nlinarith only [mul_lt_mul_of_pos_right (row i) hr]
  let S := closedBall c r
  let f : S → S := fun x => ⟨T x.val, hmap _ x.property⟩
  letI : Nonempty S := ⟨⟨c, hc⟩⟩
  letI : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  obtain ⟨j, _, hj⟩ := exists_max_image univ b univ_nonempty
  let K : ℝ≥0 := ⟨b j, hb j⟩
  have hf : ContractingWith K f := by
    constructor
    · change b j < 1
      linarith [ha j, row j]
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (T x.val) (T y.val) ≤ b j * dist x.val y.val
      apply (dist_pi_le_iff (mul_nonneg (hb j) dist_nonneg)).mpr
      intro i
      exact (lip _ x.property _ y.property i).trans
        (mul_le_mul_of_nonneg_right (hj i (mem_univ _)) dist_nonneg)
  let z := hf.fixedPoint f
  have hz : f z = z := hf.fixedPoint_isFixedPt
  refine ⟨z.val, ⟨z.property, congrArg Subtype.val hz⟩, ?_⟩
  rintro y ⟨hy, hTy⟩
  let u : S := ⟨y,hy⟩
  have hu : f u = u := Subtype.ext hTy
  exact congrArg Subtype.val (hf.fixedPoint_unique' hu hz)

/-- Equation (13.6) forces the same unambiguous nearest integer everywhere
on the closed box. -/
theorem rounding_cell (c x : V) (r N : ℝ) (hN : 0 < N)
    (hx : x ∈ closedBall c r) (t : Fin 63 → ℤ)
    (ht : ∀ i, |N * c i - t i| + N*r < 1/2) :
    ∀ i, |N * x i - t i| < 1/2 := by
  intro i
  have h := (dist_le_pi_dist x c i).trans (mem_closedBall.mp hx)
  rw [Real.dist_eq] at h
  calc
    _ = |(N*c i-t i) + N*(x i-c i)| := by congr 1; ring
    _ ≤ |N*c i-t i| + |N*(x i-c i)| := abs_add_le _ _
    _ ≤ |N*c i-t i| + N*r := by
      rw [abs_mul, abs_of_pos hN]
      exact add_le_add_left (mul_le_mul_of_nonneg_left h hN.le) _
    _ < _ := ht i

/-- Row estimate from the entrywise error of an approximate derivative.
The matrix L represents I-CJ/(RQ), while w is the entrywise error radius
after left multiplication by C/R. -/
theorem derivative_rows (D : V →L[ℝ] ℝ) (L B : V) (w : ℝ)
    (rep : ∀ v, D v = ∑ j, B j * v j)
    (err : ∀ j, |B j - L j| ≤ w) :
    ‖D‖ ≤ ∑ j, |L j| + 63*w := by
  have hw : 0 ≤ w := (abs_nonneg _).trans (err 0)
  apply ContinuousLinearMap.opNorm_le_bound D (by positivity)
  intro v
  rw [Real.norm_eq_abs, rep]
  calc
    _ ≤ ∑ j, |B j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|L j| + w) * ‖v‖ := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      have hv : |v j| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm v j
      have hb : |B j| ≤ |L j| + w := by
        have hb' := abs_sub_abs_le_abs_sub (B j) (L j)
        linarith [err j]
      exact mul_le_mul hb hv (abs_nonneg _) (by positivity)
    _ = _ := by rw [← sum_mul, sum_add_distrib]; simp

/-- From a Jacobian error δ to the preconditioned, per-entry error used
in derivative_rows. P represents a row of C/R. -/
theorem precondition_entry (P actual approx : V) (d δ : ℝ)
    (err : ∀ k, |actual k - approx k| ≤ δ) :
    |(d - ∑ k, P k * actual k) - (d - ∑ k, P k * approx k)| ≤
      (∑ k, |P k|) * δ := by
  rw [show (d - ∑ k, P k * actual k) - (d - ∑ k, P k * approx k) =
    (∑ k, P k * approx k) - ∑ k, P k * actual k by ring]
  rw [← sum_sub_distrib, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  rw [← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (err k) (abs_nonneg _)

/-- Mean-value step for one scalar component on the full box. -/
theorem row_lipschitz (T : V → V) (c : V) (r : ℝ) (i : Fin 63)
    (D : V → V →L[ℝ] ℝ) (b : ℝ)
    (hd : ∀ x ∈ closedBall c r, HasFDerivAt (fun u => T u i) (D x) x)
    (hb : ∀ x ∈ closedBall c r, ‖D x‖ ≤ b)
    (x : V) (hx : x ∈ closedBall c r) (y : V) (hy : y ∈ closedBall c r) :
    dist (T x i) (T y i) ≤ b * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hd z hz).hasFDerivWithinAt) hb hy hx

/-- The integer ceiling margin (13.5). Q≥128 is already sufficient. -/
theorem prefix_margin (Q : ℝ) (hq : 128 ≤ Q) :
    (2*(2*540+1092+540*1092/Q)+1)/Q < 16384/Q := by
  have h : 0 < Q := by linarith
  have h' : 540 * 1092 / Q ≤ 540*1092/128 := by
    rw [div_le_div_iff₀ h (by norm_num)]
    linarith
  apply (div_lt_div_iff_of_pos_right h).mpr
  linarith

abbrev Mat := Fin 63 → V

def applyRows (P : Mat) (v : V) : V :=
  fun i => ∑ k, P i k * v k

def update (P : Mat) (g : V → V) (x : V) : V :=
  x - applyRows P (g x)

def defect (P A : Mat) (i j : Fin 63) : ℝ :=
  (if i = j then 1 else 0) - ∑ k, P i k * A k j

def rowSize (P : Mat) (i : Fin 63) : ℝ := ∑ k, |P i k|

def rowBound (P J : Mat) (δ : ℝ) (i : Fin 63) : ℝ :=
  (∑ j, |defect P J i j|) + 63 * (rowSize P i * δ)

def rowsLin (P : Mat) : V →ₗ[ℝ] V where
  toFun := applyRows P
  map_add' := by
    intro x y; funext i; simp [applyRows, mul_add, sum_add_distrib]
  map_smul' := by
    intro a y; funext i; simp [applyRows, mul_sum, mul_left_comm]

/-- A small defect of the left-preconditioned derivative rules out a kernel
of either square factor, by finite dimensionality. -/
theorem ker_of_small_defect (P A : Mat) (D : Fin 63 → V →L[ℝ] ℝ)
    (rep : ∀ i v, D i v = ∑ j, defect P A i j * v j)
    (small : ∀ i, ‖D i‖ < 1) :
    ∀ v, applyRows P v = 0 → v = 0 := by
  have inject : Function.Injective ((rowsLin P).comp (rowsLin A)) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    change applyRows P (applyRows A v) = 0 at hv
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    have ht : dist v 0 < ‖v‖ := by
      rw [dist_pi_lt_iff hp]
      intro i
      have hei : D i v = v i := by
        rw [rep]
        unfold defect
        simp_rw [sub_mul, sum_sub_distrib, sum_mul]
        rw [sum_comm (f := fun j k => P i k * A k j * v j)]
        have hh := congrFun hv i
        change (∑ k, P i k * ∑ j, A k j * v j) = 0 at hh
        simp_rw [mul_sum, ← mul_assoc] at hh
        rw [hh]
        simp
      simpa [hei] using ((D i).le_opNorm v).trans_lt (show ‖D i‖ * ‖v‖ < ‖v‖ by
        simpa using mul_lt_mul_of_pos_right (small i) hp)
    simp at ht
  have hsur := LinearMap.injective_iff_surjective.mp inject
  have hP : Function.Surjective (rowsLin P) := Function.Surjective.of_comp
    (g := (rowsLin A)) hsur
  intro v hv
  apply LinearMap.injective_iff_surjective.mpr hP
  rw [map_zero]
  exact hv

/-- The contraction part of Proposition 13.1 in normalized variables.
P=C/R, J is the stored Jacobian divided by Q, E=2e/Q and δ is (13.2).
A is the true Jacobian of the residual. Assumptions include the row
differentiation formula for the update, the entrywise derivative error and
the residual bound. Trivial kernel of the preconditioner follows. The
identification of a zero of g with the target circuit and the algebraicity
of the zero are separate arguments. -/
theorem certified_zero (g : V → V) (c : V) (r E δ : ℝ)
    (hr : 0 < r) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (P J : Mat) (A : V → Mat) (D : Fin 63 → V → V →L[ℝ] ℝ)
    (hres : ∀ i, |g c i| ≤ E)
    (hd : ∀ i, ∀ x ∈ closedBall c r,
      HasFDerivAt (fun u => update P g u i) (D i x) x)
    (hrep : ∀ i, ∀ x ∈ closedBall c r, ∀ v,
      D i x v = ∑ j, defect P (A x) i j * v j)
    (herr : ∀ x ∈ closedBall c r, ∀ k j, |A x k j - J k j| ≤ δ)
    (hrow : ∀ i, rowSize P i * E / r + rowBound P J δ i < 1) :
    ∃! x : V, x ∈ closedBall c r ∧ g x = 0 := by
  have hz (i : Fin 63) : 0 ≤ rowSize P i :=
    sum_nonneg fun _ _ => abs_nonneg _
  have hbound (i : Fin 63) : 0 ≤ rowBound P J δ i := by
    have := hz i
    unfold rowBound
    positivity
  have hc (i : Fin 63) :
      dist (update P g c i) (c i) ≤ rowSize P i * E / r * r := by
    rw [div_mul_cancel₀ _ hr.ne', Real.dist_eq]
    change |c i - (∑ k, P i k * g c k) - c i| ≤ (∑ k, |P i k|) * E
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hres k) (abs_nonneg _)
  have hl (i : Fin 63) (x : V) (hx : x ∈ closedBall c r) :
      ‖D i x‖ ≤ rowBound P J δ i := by
    apply derivative_rows (D i x) (defect P J i) (defect P (A x) i)
      (rowSize P i * δ) (hrep i x hx)
    intro j
    exact precondition_entry (P i) (fun k => A x k j) (fun k => J k j)
      (if i = j then 1 else 0) δ (fun k => herr x hx k j)
  have hu := row_contraction (update P g) c r hr (fun i => rowSize P i * E / r)
    (rowBound P J δ) (fun i => div_nonneg (mul_nonneg (hz i) hE) hr.le) hbound hrow hc
    (fun x hx y hy i => row_lipschitz _ c r i _ _ (hd i) (hl i) x hx y hy)
  have hcc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have ker := ker_of_small_defect P (A c) (fun i => D i c)
    (fun i => hrep i c hcc) (fun i =>
      (hl i c hcc).trans_lt ((le_add_of_nonneg_left
        (div_nonneg (mul_nonneg (hz i) hE) hr.le)).trans_lt (hrow i)))
  have hfix (x : V) : update P g x = x ↔ g x = 0 := by
    unfold update
    constructor
    · intro h
      apply ker
      exact sub_eq_self.mp h
    · intro h
      rw [h, sub_eq_self]
      funext i
      simp [applyRows]
  simpa only [hfix] using hu

/-- A nearest-integer field satisfying the usual half-step bound must
be the advertised field throughout the box. This statement is independent
of the convention used for a half-integer tie. -/
theorem unique_rounding (c x : V) (r N : ℝ) (hN : 0 < N)
    (hx : x ∈ closedBall c r) (t u : Fin 63 → ℤ)
    (ht : ∀ i, |N*c i - t i| + N*r < 1/2)
    (hu : ∀ i, |N*x i - u i| ≤ 1/2) : u = t := by
  funext i
  have ha := abs_lt.mp (rounding_cell c x r N hN hx t ht i)
  have hb := abs_le.mp (hu i)
  apply le_antisymm
  · rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℝ)]
    push_cast
    linarith
  · rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℝ)]
    push_cast
    linarith

/-- The three contributions to δ in (13.2), including the strict
integer-grid margin of (13.5). -/
theorem derivative_budget (trueAtX trueAtC prefixAtC approx Q e r : ℝ)
    (hq : 128 ≤ Q)
    (variation : |trueAtX - trueAtC| ≤ 64 * 63 * r)
    (replacement : |trueAtC - prefixAtC| ≤ 4*e/Q)
    (round : |prefixAtC - approx| ≤ (2*(2*540+1092+540*1092/Q)+1)/Q) :
    |trueAtX - approx| ≤ (16384+4*e)/Q + 64*63*r := by
  rw [add_div]
  linarith only [abs_sub_le trueAtX trueAtC approx, abs_sub_le trueAtC prefixAtC approx,
    variation, replacement, round.trans_lt (prefix_margin Q hq)]

end
end SU8.Box

