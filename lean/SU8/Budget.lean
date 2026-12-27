import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean

/-!
# Direct stereographic encoding and the QIS63 error certificate

The constants are exact rationals. The entrywise computations use 128 real
coordinates for the real and imaginary parts of an 8 × 8 matrix.
-/

namespace SU8.Budget
open Finset
noncomputable section

def eta (p : ℕ) : ℝ := 1 / 2 ^ p
def denom (p : ℕ) : ℝ := 2 ^ (p + 8) - 1
def grid (p : ℕ) : ℝ := 2 ^ (p + 44)
def scale (p : ℕ) : ℝ := 2 ^ (p + 17)

theorem eta_pos (p : ℕ) : 0 < eta p := by unfold eta; positivity
theorem grid_pos (p : ℕ) : 0 < grid p := by unfold grid; positivity
theorem scale_pos (p : ℕ) : 0 < scale p := by unfold scale; positivity

theorem denom_pos (p : ℕ) : 0 < denom p := by
  have h := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (Nat.le_add_left 8 p)
  unfold denom
  norm_num at h
  linarith

theorem denom_eta (p : ℕ) (hp : 1 ≤ p) : 255.5 ≤ denom p * eta p := by
  have h := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hp
  have ht : 0 < (2:ℝ)^p := by positivity
  unfold eta denom
  rw [pow_add, ← mul_div_assoc, le_div_iff₀ ht]
  norm_num at h ⊢
  linarith

theorem inv_grid (p : ℕ) : 1 / grid p = eta p / 2^44 := by
  unfold grid eta
  rw [pow_add, div_div]

theorem inv_scale (p : ℕ) : 1 / scale p = eta p / 2^17 := by
  unfold scale eta
  rw [pow_add, div_div]

/-- Upper bounds for the five real square roots in (10.4). -/
theorem block_constant :
    Real.sqrt 8 * (4 * Real.sqrt 7 + Real.sqrt 6 + Real.sqrt 8 +
      2 * Real.sqrt 5 + Real.sqrt 11) < 0.26181 * 255.5 := by
  have h5 : Real.sqrt 5 ≤ 2.236068 := by rw [Real.sqrt_le_iff]; norm_num
  have h6 : Real.sqrt 6 ≤ 2.449490 := by rw [Real.sqrt_le_iff]; norm_num
  have h7 : Real.sqrt 7 ≤ 2.645752 := by rw [Real.sqrt_le_iff]; norm_num
  have h8 : Real.sqrt 8 ≤ 2.828428 := by rw [Real.sqrt_le_iff]; norm_num
  have h11 : Real.sqrt 11 ≤ 3.316625 := by rw [Real.sqrt_le_iff]; norm_num
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h8 (by positivity))
  linarith

def geometricBound (p : ℕ) : ℝ :=
  Real.sqrt 8 / denom p * (4 * Real.sqrt 7 + Real.sqrt 6 + Real.sqrt 8 +
      2 * Real.sqrt 5 + Real.sqrt 11)

/-- (10.4) after the geometric estimate by the sum of the nine block speeds. -/
theorem direct_rounding_bound (p : ℕ) (hp : 1 ≤ p) :
    geometricBound p < 0.26181 * eta p := by
  unfold geometricBound
  rw [div_mul_eq_mul_div, div_lt_iff₀ (denom_pos p)]
  linarith only [block_constant, denom_eta p hp]

/-- The ceiling in (10.5) is the least natural number passing a squared test. -/
theorem ceiling_test {s E : ℝ} (hs : 0 ≤ s) (hE : 0 ≤ E) (k : ℕ) :
    ⌈s * Real.sqrt E⌉₊ ≤ k ↔ s ^ 2 * E ≤ (k:ℝ) ^ 2 := by
  rw [Nat.ceil_le, ← sq_le_sq₀ (by positivity : 0 ≤ s * Real.sqrt E)
    (by positivity : 0 ≤ (k:ℝ)), mul_pow, Real.sq_sqrt hE]

def certificate (p : ℕ) (E : ℝ) : ℝ :=
  (⌈scale p * Real.sqrt E⌉₊ : ℝ) / scale p + 140 / grid p

theorem ceiling_bounds (p : ℕ) (E : ℝ) :
    Real.sqrt E + 140 / grid p ≤ certificate p E ∧
    certificate p E < Real.sqrt E + 1 / scale p + 140 / grid p := by
  have hs := scale_pos p
  unfold certificate
  constructor
  · apply add_le_add_right
    rw [le_div_iff₀ hs, mul_comm]
    exact Nat.le_ceil _
  · apply add_lt_add_right
    rw [div_lt_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne', mul_comm (Real.sqrt E)]
    exact Nat.ceil_lt_add_one (by positivity)

abbrev Entries := Fin 128 → ℝ

def energy (x y : Entries) : ℝ := ∑ i, (x i - y i)^2

def frob (x y : Entries) : ℝ := Real.sqrt (energy x y)

theorem energy_nonneg (x y : Entries) : 0 ≤ energy x y := by
  unfold energy
  exact sum_nonneg fun i _ => sq_nonneg _

theorem frob_symm (x y : Entries) : frob x y = frob y x := by
  unfold frob energy
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem frob_tri (x y z : Entries) : frob x z ≤ frob x y + frob y z := by
  have hc := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => x i - y i) (fun i => y i - z i)
  change ∑ i, (x i - y i) * (y i - z i) ≤ frob x y * frob y z at hc
  have he : energy x z = energy x y + energy y z +
      2 * ∑ i, (x i - y i) * (y i - z i) := by
    unfold energy
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hp (a b : Entries) : 0 ≤ frob a b := Real.sqrt_nonneg _
  have hs (a b : Entries) : frob a b ^ 2 = energy a b := Real.sq_sqrt (energy_nonneg _ _)
  apply (sq_le_sq₀ (hp x z) (add_nonneg (hp x y) (hp y z))).mp
  rw [add_sq, hs, hs, hs, he]
  linarith

/-- The 128-component grid budget in §10.4. The hypothesis allows either tie rule. -/
theorem grid_error (p : ℕ) (A R : Entries)
    (h : ∀ i, |A i - R i| ≤ (1 / 2) / grid p) :
    frob A R ≤ 12 / grid p := by
  have hg := grid_pos p
  have hc : energy A R ≤ (128:ℝ) * ((1 / 2) / grid p)^2 := by
    have hs := sum_le_card_nsmul univ (fun i => (A i - R i)^2) ((((1:ℝ)/2) / grid p)^2)
      (fun i _ => by
        exact sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2)
    simpa [energy, nsmul_eq_mul] using hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hc.trans ?_⟩
  rw [div_pow, div_pow, div_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  norm_num

/-- Norm interface for a distance on matrices in the 128-coordinate layout.
The hypotheses are precisely the standard operator/Frobenius comparisons
and the operator-distance triangle inequality. -/
structure OpLaws (op : Entries → Entries → ℝ) : Prop where
  tri : ∀ x y z, op x z ≤ op x y + op y z
  upper : ∀ x y, op x y ≤ frob x y
  lower : ∀ x y, frob x y ≤ Real.sqrt 8 * op x y

theorem input_enclosure {op : Entries → Entries → ℝ} (H : OpLaws op)
    (p : ℕ) (A R U : Entries) (ρ : ℝ)
    (hρ : ρ ≤ 1 / 2^(p+37)) (hR : op R U ≤ ρ)
    (hg : ∀ i, |A i - R i| ≤ (1/2) / grid p) :
    op A U ≤ 140 / grid p := by
  have h128 : 1 / (2:ℝ)^(p+37) = 128 / grid p := by
    unfold grid
    rw [pow_add, pow_add]
    field_simp
    ring
  have hG := (H.upper A R).trans (grid_error p A R hg)
  have hh := H.tri A R U
  rw [h128] at hρ
  exact hh.trans ((add_le_add hG (hR.trans hρ)).trans (by rw [← add_div]; norm_num))

/-- Soundness for any candidate, regardless of how it was found. -/
theorem certificate_sound {op : Entries → Entries → ℝ} (H : OpLaws op)
    (p : ℕ) (W A U : Entries) (h : op A U ≤ 140 / grid p) :
    op W U ≤ certificate p (energy W A) := by
  refine (H.tri W A U).trans ?_
  exact (add_le_add (H.upper W A) h).trans (ceiling_bounds p (energy W A)).1

/-- The two scalar contributions from the input denominator. -/
theorem input_constants (p : ℕ) :
    140 / grid p = 140 * (eta p / 2 ^ 44) ∧
    1 / (2:ℝ) ^ (p+37) = eta p / 2 ^ 37 := by
  constructor
  · rw [← inv_grid]; ring
  · unfold eta
    rw [pow_add, div_div]

/-- The geometric bound on the nine blocks and the error in (10.1)
are supplied by the structural part of the synthesis. -/
theorem assembled_error (p : ℕ) (hp : 1 ≤ p) (W Wstar U : Entries)
    (hpre : frob Wstar U < (1/4096 + 1/32) * eta p)
    (hpost : frob W Wstar ≤ geometricBound p) :
    frob W U < (1/4096 + 1/32 + 0.26181) * eta p := by
  have h := hpost.trans_lt (direct_rounding_bound p hp)
  linarith only [frob_tri W Wstar U, h, hpre]

/-- (10.6) and both verifier inequalities. The geometric estimate (first
inequality in 10.4), upstream approximation (10.1), certified input radius,
nearest grid error and norm laws are explicit hypotheses. No success or
acceptance hypothesis appears. The output includes the (1.4) error bound. -/
theorem single_frame_budget {op : Entries → Entries → ℝ} (H : OpLaws op)
    (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (hε : eta p ≤ ε)
    (W Wstar U R A : Entries) (ρ : ℝ)
    (hρ : ρ ≤ 1 / 2^(p+37)) (hR : op R U ≤ ρ)
    (hg : ∀ i, |A i - R i| ≤ (1/2) / grid p)
    (hpre : frob Wstar U < (1/4096 + 1/32) * eta p)
    (hpost : frob W Wstar ≤ geometricBound p) :
    let b := certificate p (energy W A)
    op W U ≤ b ∧ b < 0.294 * eta p ∧ b < ε ∧
    b ≤ 3 * eta p / 4 ∧ frob W R ≤ 3 * eta p / 4 - ρ := by
  dsimp only
  have he := eta_pos p
  have hw := assembled_error p hp W Wstar U hpre hpost
  have hA := input_enclosure H p A R U ρ hρ hR hg
  have h8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_iff]; norm_num
  have hcomp (X : Entries) (c : ℝ) (hc : 0 ≤ c) (h : op X U ≤ c) :
      frob U X ≤ 3 * c := by
    rw [frob_symm]
    exact (H.lower X U).trans ((mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h8 hc))
  have hG := grid_pos p
  have hUA := hcomp A (140 / grid p) (by positivity) hA
  have hUR := hcomp R (1 / 2^(p+37)) (by positivity) (hR.trans hρ)
  have hupper := (ceiling_bounds p (energy W A)).2
  change certificate p (energy W A) < frob W A + 1 / scale p + 140 / grid p at hupper
  rw [inv_scale, (input_constants p).1] at hupper
  rw [(input_constants p).1] at hUA
  rw [(input_constants p).2] at hUR hρ
  have hb : certificate p (energy W A) < 0.294 * eta p := by
    linarith only [he, hw, hUA, hupper, frob_tri W U A]
  refine ⟨certificate_sound H p W A U hA, hb, ?_, ?_, ?_⟩
  · linarith only [he, hb, hε]
  · linarith only [he, hb]
  · linarith only [he, hw, hUR, hρ, frob_tri W U R]

/-- Nearest-integer rounding, with ties away from the origin. -/
def nearest (x : ℝ) : ℤ :=
  if x < 0 then -⌊-x+1/2⌋ else ⌊x+1/2⌋

theorem nearest_error (x : ℝ) : |(nearest x : ℝ) - x| ≤ 1/2 := by
  unfold nearest
  split
  · simp only [Int.cast_neg]
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (-x+1/2), Int.lt_floor_add_one (-x+1/2)]
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le (x+1/2), Int.lt_floor_add_one (x+1/2)]

theorem nearest_in_range (n : ℤ) (x : ℝ) (h : |x| ≤ (n:ℝ)) :
    -n ≤ nearest x ∧ nearest x ≤ n := by
  have hh := abs_le.mp (nearest_error x)
  have hx := abs_le.mp h
  constructor
  · have ht : -n < nearest x + 1 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith
    exact Int.lt_add_one_iff.mp ht
  · have ht : nearest x < n + 1 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith
    exact Int.lt_add_one_iff.mp ht

/-- The integer range with its excluded negative code in (10.3). -/
theorem field_range (p : ℕ) (u : ℝ) (h : |u| ≤ 1) :
    -((2:ℤ)^(p+8)-1) ≤ nearest (denom p*u) ∧
    nearest (denom p*u) ≤ (2:ℤ)^(p+8)-1 := by
  apply nearest_in_range
  rw [abs_mul, abs_of_pos (denom_pos p)]
  push_cast
  exact (mul_le_mul_of_nonneg_left h (denom_pos p).le).trans (by rw [mul_one]; rfl)

/-- The inverse stereographic expression in (10.3) has squared length one.
This holds for any number of coordinates, before imposing legal field bounds. -/
theorem chart_unit {d : ℕ} (t : Fin d → ℝ) (N : ℝ) (hN : 0 < N) :
    let r := ∑ j, (t j)^2
    ((N^2-r)/(N^2+r))^2 + ∑ j, (2*N*t j/(N^2+r))^2 = 1 := by
  dsimp only
  let r := ∑ j, (t j)^2
  have hr : 0 ≤ r := sum_nonneg fun i _ => sq_nonneg _
  have hden : 0 < N^2 + r := by positivity
  have hs : ∑ j, (2*N*t j/(N^2+r))^2 = (2*N/(N^2+r))^2 * r := by
    unfold r
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hs]
  change ((N^2-r)/(N^2+r))^2 + (2*N/(N^2+r))^2 * r = 1
  field_simp
  ring

/-- Switching to the hemisphere with nonnegative first coordinate puts
the stereographic parameters inside the closed unit ball. -/
theorem chart_ball {d : ℕ} (x : Fin d → ℝ) (x₀ : ℝ) (h₀ : 0 ≤ x₀)
    (h : x₀^2 + ∑ i, (x i)^2 = 1) :
    ∑ i, (x i/(1+x₀))^2 ≤ 1 := by
  simp_rw [div_pow, div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < (1+x₀)^2)]
  nlinarith [sq_nonneg x₀]

/-- Sum of squares of the coordinate perturbations in a chart. -/
theorem chart_rounding {d : ℕ} (p : ℕ) (u : Fin d → ℝ) :
    ∑ i, ((nearest (denom p * u i) : ℝ) / denom p - u i)^2 ≤
      (d:ℝ) / (4 * denom p ^ 2) := by
  have hn := denom_pos p
  calc
    _ ≤ ∑ _i : Fin d, (1 / (4 * denom p ^ 2) : ℝ) := by
      apply sum_le_sum
      intro i _
      have he := abs_le.mp (nearest_error (denom p * u i))
      have hb := sq_le_sq' he.1 he.2
      rw [div_sub' hn.ne', div_pow]
      apply le_trans (div_le_div_of_nonneg_right hb (sq_nonneg _))
      exact le_of_eq (by ring)
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Squared norm of the rational expression for the directional derivative
of the inverse stereographic chart. Differentiability itself is not assumed here. -/
def tangentSq {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  let r := ∑ j, (u j)^2
  let b := ∑ j, u j * v j
  (-4*b/(1+r)^2)^2 + ∑ i, ((2*(1+r)*v i - 4*b*u i)/(1+r)^2)^2

theorem chart_tangent_identity {d : ℕ} (u v : Fin d → ℝ) :
    tangentSq u v = 4 * (∑ i, (v i)^2) / (1 + ∑ i, (u i)^2)^2 := by
  let r := ∑ j, (u j)^2
  let b := ∑ j, u j * v j
  have hr : 0 ≤ r := sum_nonneg fun i _ => sq_nonneg _
  have hd : 0 < 1 + r := by positivity
  have he :
      (∑ i, (2*(1+r)*v i - 4*b*u i)^2) =
        4*(1+r)^2 * (∑ i, (v i)^2) - 16*(1+r)*b * b + 16*b^2 * r := by
    have h : (∑ i, (2*(1+r)*v i - 4*b*u i)^2) =
        4*(1+r)^2 * (∑ i, (v i)^2) - 16*(1+r)*b * (∑ i, u i * v i) +
        16*b^2 * (∑ i, (u i)^2) := by
      rw [mul_sum _ _ (4*(1+r)^2), mul_sum _ _ (16*(1+r)*b),
        mul_sum _ _ (16*b^2), ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    exact h
  change (-4*b/(1+r)^2)^2 + (∑ i, ((2*(1+r)*v i - 4*b*u i)/(1+r)^2)^2) =
    4 * (∑ i, (v i)^2) / (1+r)^2
  have ht : (∑ i, ((2*(1+r)*v i - 4*b*u i)/(1+r)^2)^2) =
      (∑ i, (2*(1+r)*v i - 4*b*u i)^2) / ((1+r)^2)^2 := by
    simp_rw [div_pow, div_eq_mul_inv, ← sum_mul]
  rw [ht, he]
  field_simp
  ring

/-- The chart speed bound used in §10.3, uniformly at every point of
the segment (in fact at any base point), including points on the equator. -/
theorem chart_speed_bound {d : ℕ} (p : ℕ) (u base : Fin d → ℝ) :
    tangentSq base (fun i => (nearest (denom p * u i) : ℝ) / denom p - u i) ≤
      (d : ℝ) / denom p ^ 2 := by
  rw [chart_tangent_identity]
  have hb : 1 ≤ (1 + ∑ i, (base i)^2)^2 := by
    have hx : 0 ≤ ∑ i, (base i)^2 := sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hn := denom_pos p
  apply le_trans (div_le_self (mul_nonneg (by norm_num) (sum_nonneg fun i _ => sq_nonneg _)) hb)
  apply le_trans (mul_le_mul_of_nonneg_left (chart_rounding p u) (by norm_num : (0:ℝ) ≤ 4))
  exact le_of_eq (by ring)

def blockDimension : Fin 9 → ℝ := ![7,7,7,6,7,8,5,5,11]

/-- Aggregate nine bounds on squared block speeds into the exact constant
in the middle expression of (10.4). No bound on a condition number is needed. -/
theorem sum_block_speeds (p : ℕ) (length : Fin 9 → ℝ)
    (hs : ∀ i, length i ^ 2 ≤ 8 * blockDimension i / denom p ^ 2) :
    ∑ i, length i ≤ geometricBound p := by
  have hn := denom_pos p
  calc
    _ ≤ ∑ i, (Real.sqrt 8 / denom p) * Real.sqrt (blockDimension i) := by
      apply sum_le_sum
      intro i _
      apply le_trans (le_abs_self _)
      apply le_trans (Real.le_sqrt (abs_nonneg (length i))
        (le_trans (sq_nonneg (length i)) (hs i)) |>.mpr (by rw [sq_abs]; exact hs i))
      have hbd : 0 ≤ blockDimension i := by
        have h := (sq_nonneg (length i)).trans (hs i)
        rw [le_div_iff₀ (by positivity : 0 < denom p ^ 2)] at h
        linarith
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn.le, Real.sqrt_mul (by norm_num)]
      exact le_of_eq (by ring)
    _ = _ := by
      rw [← mul_sum]
      unfold geometricBound
      congr 1
      simp [Fin.sum_univ_succ, blockDimension]
      ring

/-- Any closest grid point, including ties-to-even, meets the input hypothesis. -/
theorem grid_step (p : ℕ) (a x : ℝ)
    (h : ∀ z : ℤ, |a - x| ≤ |(z:ℝ) / grid p - x|) :
    |a - x| ≤ (1 / 2) / grid p := by
  have hp := grid_pos p
  apply le_trans (h (nearest (grid p * x)))
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (nearest_error _) hp.le

/-- Telescoping for successive finite replacements of blocks. -/
theorem telescoping (X : ℕ → Entries) (n : ℕ) :
    frob (X 0) (X n) ≤ ∑ i : Fin n, frob (X i.val) (X (i.val+1)) := by
  induction n with
  | zero => simp [frob, energy]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (frob_tri (X 0) (X n) (X (n+1))).trans (add_le_add ih (le_refl _))

/-- A second interface to (1.4) using individual block replacement bounds.
X 0 is the rounded word and X 9 the unrounded one.
The path is an input, as are the proxy and perturbation estimates and
the nine squared Frobenius increments supplied by circuit geometry.
The grid hypothesis permits any choice among closest points. -/
theorem single_frame_from_steps {op : Entries → Entries → ℝ} (H : OpLaws op)
    (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (hε : eta p ≤ ε)
    (X : ℕ → Entries) (Ustar U R A : Entries) (ρ : ℝ)
    (hρ : ρ ≤ 1 / 2^(p+37)) (hR : op R U ≤ ρ)
    (hgrid : ∀ i, ∀ z : ℤ, |A i - R i| ≤ |(z:ℝ) / grid p - R i|)
    (hproxy : frob Ustar U < eta p / 4096)
    (hperturb : frob (X 9) Ustar ≤ eta p / 32)
    (hstep : ∀ i : Fin 9, frob (X i.val) (X (i.val+1)) ^ 2 ≤
      8 * blockDimension i / denom p ^ 2) :
    let b := certificate p (energy (X 0) A)
    op (X 0) U ≤ b ∧ b < 0.294 * eta p ∧ b < ε ∧
    b ≤ 3 * eta p / 4 ∧ frob (X 0) R ≤ 3 * eta p / 4 - ρ := by
  apply single_frame_budget H p hp ε hε (X 0) (X 9) U R A ρ hρ hR
  · exact fun i => grid_step p _ _ (hgrid i)
  · linarith only [hproxy, hperturb, frob_tri (X 9) Ustar U]
  · exact (telescoping X 9).trans (sum_block_speeds p _ hstep)

/-- The unrounded chart recovers the sphere point. At the equator the
denominator 1 + x₀ is still positive. -/
theorem chart_roundtrip {d : ℕ} (x : Fin d → ℝ) (x₀ : ℝ) (h₀ : 0 ≤ x₀)
    (h : x₀^2 + ∑ i, (x i)^2 = 1) :
    let u := fun i => x i / (1+x₀)
    let s := ∑ i, (u i)^2
    (1-s)/(1+s) = x₀ ∧ ∀ i, 2*u i/(1+s) = x i := by
  have hp : 0 < 1+x₀ := by linarith
  let s := ∑ i, (x i/(1+x₀))^2
  have hs : 1+s = 2/(1+x₀) := by
    unfold s
    simp_rw [div_pow, div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
    field_simp
    linarith only [congrArg (fun a : ℝ => a * (1 + x₀)) h]
  change (1-s)/(1+s) = x₀ ∧ ∀ i, 2*(x i/(1+x₀))/(1+s) = x i
  have hs' : 1-s = 2*x₀/(1+x₀) := by
    rw [eq_div_iff hp.ne'] at hs ⊢
    linarith
  rw [hs', hs]
  constructor
  · field_simp
  · intro i
    field_simp

end
end SU8.Budget

