import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Algebra of the two triples and the junction

The scope is explicit. We use real coordinates, in the order of the manuscript.
The input to the determinant calculation is the commutator in §7.2. The witness
Theorem in §8 uses a binary cubic and the block identities as hypotheses.
No theorem in this file takes global SU(8) coverage as a hypothesis.
-/

namespace SU8.Junction

section Left

/-- Determinant of a 3 by 3 matrix with zero diagonal, in row order. -/
def detOff (a12 a13 a21 a23 a31 a32 : ℝ) : ℝ :=
  a12 * a23 * a31 + a13 * a21 * a32

/-- The six off-diagonal entries of [Oᵣ,diag(x,y,z)] from (7.4). -/
def commDet (a b c d x y z : ℝ) : ℝ :=
  detOff (2 * (b*c + a*d) * (y-x)) (2 * (b*d - a*c) * (z-x))
    (2 * (b*c - a*d) * (x-y)) (2 * (c*d + a*b) * (z-y))
    (2 * (b*d + a*c) * (x-z)) (2 * (c*d - a*b) * (y-z))

/-- The signed polynomial behind (7.3), before taking absolute values. -/
theorem commDet_factor (a b c d x y z : ℝ)
    (h : a^2+b^2+c^2+d^2=1) :
    commDet a b c d x y z = 16*a*b*c*d*(x-y)*(x-z)*(y-z) := by
  calc
    _ = 16*a*b*c*d*(x-y)*(x-z)*(y-z)*(a^2+b^2+c^2+d^2) := by
      unfold commDet detOff
      ring
    _ = _ := by rw [h, mul_one]

/-- Exhaustive split when the marker vanishes. -/
theorem marker_cases (a b c d x y z : ℝ)
    (h : a^2+b^2+c^2+d^2=1) (h0 : commDet a b c d x y z = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 ∨ x = y ∨ x = z ∨ y = z := by
  rw [commDet_factor a b c d x y z h] at h0
  simpa only [mul_eq_zero, sub_eq_zero, or_assoc, show (16:ℝ) ≠ 0 by norm_num,
    false_or] using h0

/-- Real homogeneous equation on the circle. The all-zero case is explicit. -/
theorem circle_choice (a b : ℝ) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ a*x+b*y=0 := by
  by_cases hz : a = 0 ∧ b = 0
  · exact ⟨1,0,by norm_num,by simp [hz.1,hz.2]⟩
  have hp : 0 < a^2+b^2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => hz ⟨ha,h⟩
      exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
  refine ⟨b / Real.sqrt (a^2+b^2), -a / Real.sqrt (a^2+b^2), ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hp.le, neg_sq,
      add_comm (b^2), div_self hp.ne']
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    rw [show a*b + b*(-a)=0 by ring, zero_div]

/-- Vanishing of all components of the cross product in (7.21).
No division by a trigonometric weight or vector norm occurs. -/
theorem left_common_axis (r₀ rₑ r_d s₀ sₑ s_d : ℝ) :
    let u := -s₀*rₑ+r₀*sₑ
    let v := s_d*rₑ-sₑ*r_d
    let w := -s₀*r_d+r₀*s_d
    ∃ c s : ℝ, c^2+s^2=1 ∧ v*c+u*s=0 ∧
      -(r_d*c-r₀*s)*(v*c+u*s)=0 ∧
      (r_d*c-r₀*s)*(u*c-v*s)-rₑ*w=0 ∧
      rₑ*(v*c+u*s)=0 := by
  intro u v w
  obtain ⟨c,s,hc,hs⟩ := circle_choice v u
  refine ⟨c,s,hc,hs,by rw [hs,mul_zero],?_,by rw [hs,mul_zero]⟩
  have ha : rₑ*w = r₀*v+r_d*u := by unfold u v w; ring
  calc
    _ = -(r₀*c+r_d*s)*(v*c+u*s)+(r₀*v+r_d*u)*(c^2+s^2)-rₑ*w := by ring
    _ = 0 := by rw [hc,hs,ha]; ring

end Left

section Right
open Real

/-- The two determinant identities in (8.15), using (8.7).
Use each of the three cyclic permutations for i,j,k. -/
theorem cartan_minors (a b c : ℝ) :
    let x₀ := cos a * cos b * cos c
    let y₀ := sin a * sin b * sin c
    let x₁ := -cos a * sin b * sin c
    let y₁ := -sin a * cos b * cos c
    let x₂ := -cos b * sin c * sin a
    let y₂ := -sin b * cos c * cos a
    let x₃ := -cos c * sin a * sin b
    let y₃ := -sin c * cos a * cos b
    2 * (x₀*y₁-y₀*x₁) = -sin (2*a)*cos (b+c)*cos (b-c) ∧
    2 * (x₂*y₃-y₂*x₃) = sin (2*a)*sin (c+b)*sin (c-b) := by
  dsimp
  rw [sin_two_mul, cos_add, cos_sub, sin_add, sin_sub]
  constructor <;> ring

/-- Coordinates of vᵢ and vⱼ in the orthonormal frame t,Jt in (8.13).
The second coordinates in this frame are -dᵢ and -dⱼ. -/
theorem determinant_rotated (x y a b c d : ℝ) (h : x^2+y^2=1) :
    (-b*x+a*y)*(c*x+d*y)-(a*x+b*y)*(-d*x+c*y)=a*d-b*c := by
  calc
    _ = (a*d-b*c)*(x^2+y^2) := by ring
    _ = _ := by rw [h, mul_one]

abbrev Col := Fin 4 → ℝ

/-- Two columns of C₊ in the F frame. Changing w to -w gives C₋. -/
def colX (s w u d : Col) : Col := fun i => s i * u i + w i * d i
def colY (s w u d : Col) : Col := fun i => -s i * d i + w i * u i

def minor (X Y : Col) (i j : Fin 4) : ℝ := X i * Y j - Y i * X j

def Full (X Y : Col) : Prop := ∃ i j, minor X Y i j ≠ 0

/-- The mean-minor formula immediately after (8.13). -/
theorem paired_minor_sum (s w u d : Col) (i j : Fin 4) :
    minor (colX s w u d) (colY s w u d) i j +
    minor (colX s (-w) u d) (colY s (-w) u d) i j =
    2 * (d i * u j - u i * d j) * (s i * s j + w i * w j) := by
  simp only [minor, colX, colY, Pi.neg_apply]
  ring

/-- Three nonzero s-coordinates suffice. Pairwise orthogonality of all three
row vectors (sᵢ,wᵢ) would contradict positive definiteness in the plane. -/
theorem no_three_orthogonal (a b c x y z : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h₁ : a*b+x*y=0) (h₂ : a*c+x*z=0) (h₃ : b*c+y*z=0) : False := by
  have eq : (a^2+x^2)*(b*c)=0 := by
    calc
      _ = a*c*(a*b+x*y) - x*y*(a*c+x*z) + x^2*(b*c+y*z) := by ring
      _ = 0 := by rw [h₁,h₂,h₃]; ring
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg x)
  exact (mul_ne_zero hp.ne' (mul_ne_zero hb hc)) eq

/-- At least one C block has independent columns. The angle conditions are
stated in the rotated coordinates, using determinant_rotated. -/
theorem full_one_side (s w u d : Col)
    (hs : ∀ i, s i ≠ 0)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0) :
    Full (colX s w u d) (colY s w u d) ∨
    Full (colX s (-w) u d) (colY s (-w) u d) := by
  by_contra h
  have hh : ∀ i j, i ≠ j → s i * s j + w i * w j = 0 := by
    intro i j hij
    have h₁ : minor (colX s w u d) (colY s w u d) i j = 0 := by
      by_contra hne
      exact h (.inl ⟨i,j,hne⟩)
    have h₂ : minor (colX s (-w) u d) (colY s (-w) u d) i j = 0 := by
      by_contra hne
      exact h (.inr ⟨i,j,hne⟩)
    have he := paired_minor_sum s w u d i j
    rw [h₁, h₂, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (by norm_num) (hd i j hij))
  exact no_three_orthogonal (s 0) (s 1) (s 2) (w 0) (w 1) (w 2)
    (hs 0) (hs 1) (hs 2) (hh 0 1 (by decide)) (hh 0 2 (by decide)) (hh 1 2 (by decide))

/-- One nonzero two-row minor suffices to cancel both coefficients. -/
theorem full_kernel (X Y : Col) (a b : ℝ) (h : Full X Y)
    (hk : ∀ i, a * X i + b * Y i = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨i,j,hij⟩ := h
  constructor
  · apply (mul_eq_zero_iff_right hij).mp
    calc
      _ = (a*X i+b*Y i)*Y j - (a*X j+b*Y j)*Y i := by unfold minor; ring
      _ = 0 := by rw [hk i,hk j]; ring
  · apply (mul_eq_zero_iff_right hij).mp
    calc
      _ = (a*X j+b*Y j)*X i - (a*X i+b*Y i)*X j := by unfold minor; ring
      _ = 0 := by rw [hk i,hk j]; ring


def dot (X Y : Col) : ℝ := ∑ i, X i * Y i
def gramDet (X Y : Col) := dot X X * dot Y Y - (dot X Y)^2

/-- Cauchy–Binet in the precise form needed for Gram lengths. -/
theorem gram_mass (X Y : Col) :
    (∑ i, ∑ j, minor X Y i j ^ 2) = 2 * gramDet X Y := by
  calc
    _ = ∑ i, ∑ j, ((X i * X i) * (Y j * Y j) + (Y i * Y i) * (X j * X j)
           - (X i * Y i) * (X j * Y j) - (X i * Y i) * (X j * Y j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      unfold minor
      ring
    _ = _ := by
      unfold gramDet dot
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

theorem gram_nonzero_iff (X Y : Col) : gramDet X Y ≠ 0 ↔ Full X Y := by
  constructor
  · intro hn
    by_contra hf
    have hm : ∀ i j, minor X Y i j = 0 := by
      intro i j
      by_contra he
      exact hf ⟨i,j,he⟩
    have hg := gram_mass X Y
    simp only [hm, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at hg
    exact hn (by linarith)
  · rintro ⟨i,j,hij⟩ hg
    have hm := gram_mass X Y
    rw [hg, mul_zero] at hm
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (minor X Y k l)))).mp hm
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => sq_nonneg (minor X Y i l))).mp (hi i (Finset.mem_univ i))
    exact hij (sq_eq_zero_iff.mp (hj j (Finset.mem_univ j)))

/-- Equal squared Gram-vector lengths and the nondegenerate signed data imply
rank two on BOTH sides. This uses no numerical singular-value separation. -/
theorem full_both (s w u d : Col)
    (hs : ∀ i, s i ≠ 0)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (hg : gramDet (colX s w u d) (colY s w u d) =
          gramDet (colX s (-w) u d) (colY s (-w) u d)) :
    Full (colX s w u d) (colY s w u d) ∧
    Full (colX s (-w) u d) (colY s (-w) u d) := by
  have he : Full (colX s w u d) (colY s w u d) ↔
      Full (colX s (-w) u d) (colY s (-w) u d) := by
    rw [← gram_nonzero_iff, ← gram_nonzero_iff, hg]
  rcases full_one_side s w u d hs hd with h | h
  · exact ⟨h, he.mp h⟩
  · exact ⟨he.mpr h, h⟩

/-- R(0,MP)=4Q in (8.5), in the quaternion convention of §7. -/
def fourQ (R : Col) (x y z : ℝ) : Col :=
  ![-R 1*x-R 2*y-R 3*z,
    R 0*x-R 2*z+R 3*y, R 0*y-R 3*x+R 1*z, R 0*z-R 1*y+R 2*x]

def seventh (R : Col) (x y z : ℝ) : ℝ :=
  fourQ R x y z 1 * x + fourQ R x y z 2 * y + fourQ R x y z 3 * z

/-- (8.11), second identity. -/
theorem seventh_factor (R : Col) (x y z : ℝ) :
    seventh R x y z = R 0 * (x^2+y^2+z^2) := by
  simp [seventh,fourQ]
  ring

theorem cubic_iff_seventh (R : Col) (x y z : ℝ) (h : 0 < x^2+y^2+z^2) :
    R 0 = 0 ↔ seventh R x y z = 0 := by
  rw [seventh_factor, mul_eq_zero_iff_right h.ne']

/-- Norm multiplicativity for the special product used to obtain Q. -/
theorem fourQ_sq (R : Col) (x y z : ℝ) :
    let Q := fourQ R x y z
    Q 0 ^ 2 + Q 1 ^ 2 + Q 2 ^ 2 + Q 3 ^ 2 =
    (R 0 ^ 2 + R 1 ^ 2 + R 2 ^ 2 + R 3 ^ 2) * (x^2+y^2+z^2) := by
  simp [fourQ]
  ring


/-- The vector with entries uᵢ(FᵀR)ᵢ obtained by the cofactor expansion
of (8.8). Projecting orthogonally to s gives length ‖P‖ by (8.9). -/
def weighted (s u d : Col) : Col :=
  ![s 0 * u 0 * (d 1 * d 2 * d 3),
    s 1 * u 1 * (d 0 * d 2 * d 3),
    s 2 * u 2 * (d 0 * d 1 * d 3),
    s 3 * u 3 * (d 0 * d 1 * d 2)]

theorem not_radial (s u d : Col)
    (hs : ∀ i, s i ≠ 0)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (c : ℝ) (h : ∀ i, weighted s u d i = s i * c) : False := by
  have h₀ : u 0 * (d 1 * d 2 * d 3) = c := by
    apply mul_left_cancel₀ (hs 0)
    rw [← mul_assoc]
    exact h 0
  have h₁ : u 1 * (d 0 * d 2 * d 3) = c := by
    apply mul_left_cancel₀ (hs 1)
    rw [← mul_assoc]
    exact h 1
  have h₂ : u 2 * (d 0 * d 1 * d 3) = c := by
    apply mul_left_cancel₀ (hs 2)
    rw [← mul_assoc]
    exact h 2
  have h₃ : u 3 * (d 0 * d 1 * d 2) = c := by
    apply mul_left_cancel₀ (hs 3)
    rw [← mul_assoc]
    exact h 3
  have h23 : d 2 * d 3 = 0 := by
    apply (mul_eq_zero_iff_left (hd 0 1 (by decide))).mp
    calc
      _ = u 1 * (d 0 * d 2 * d 3) - u 0 * (d 1 * d 2 * d 3) := by ring
      _ = 0 := by rw [h₀,h₁,sub_self]
  have h01 : d 0 * d 1 = 0 := by
    apply (mul_eq_zero_iff_left (hd 2 3 (by decide))).mp
    calc
      _ = u 3 * (d 0 * d 1 * d 2) - u 2 * (d 0 * d 1 * d 3) := by ring
      _ = 0 := by rw [h₂,h₃,sub_self]
  have both_zero_impossible : ∀ i j, i ≠ j → d i = 0 → d j = 0 → False := by
    intro i j hij hi hj
    apply hd i j hij
    rw [hi, hj, zero_mul, mul_zero, sub_self]
  rcases mul_eq_zero.mp h01 with h0 | h1 <;>
    rcases mul_eq_zero.mp h23 with h2 | h3
  · exact both_zero_impossible 0 2 (by decide) h0 h2
  · exact both_zero_impossible 0 3 (by decide) h0 h3
  · exact both_zero_impossible 1 2 (by decide) h1 h2
  · exact both_zero_impossible 1 3 (by decide) h1 h3

/-- P cannot vanish. In the orthogonal frame [s,N], the identity hlen
is ‖Nᵀv‖² = ‖v‖² - (s·v)² with v = weighted s u d. -/
theorem length_nonzero (s u d : Col) (ℓ : ℝ)
    (hs : ∀ i, s i ≠ 0)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (hu : dot s s = 1)
    (hlen : ℓ^2 = dot (weighted s u d) (weighted s u d) -
          (dot s (weighted s u d))^2) : ℓ ≠ 0 := by
  let v := weighted s u d
  let c := dot s v
  have he : (∑ i, (v i - s i * c)^2) = ℓ^2 := by
    calc
      _ = ∑ i, (v i * v i - 2*c*(s i * v i) + c^2*(s i * s i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = dot v v - 2*c * dot s v + c^2 * dot s s := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
        rfl
      _ = ℓ^2 := by
        rw [hu, hlen]
        unfold c v
        ring
  intro hz
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at he
  apply not_radial s u d hs hd c
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg (v k - s k * c))).mp he i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)


/-- Real data at a given direction t. Columns Fᵢ express the quaternion
frame and (x,y,z) is MP. -/
structure RightFrame where
  s : Col
  w : Col
  u : Col
  d : Col
  R : Col
  F : Fin 4 → Col
  x : ℝ
  y : ℝ
  z : ℝ
  ℓ : ℝ
  δ : ℝ
  β : ℝ

def RightFrame.q4 (p : RightFrame) := fourQ p.R p.x p.y p.z

/-- Explicit interface to the preceding block algebra. The hypotheses are
(8.13), the norm of s, the cofactor projection formula from (8.8)–(8.9),
Gram-determinant equality, and the two equations in (8.12) for 4Q.
The nonvanishing of P, MP and Q is NOT assumed. -/
structure Protected (p : RightFrame) : Prop where
  hs : ∀ i, p.s i ≠ 0
  hd : ∀ i j, i ≠ j → p.d i * p.u j - p.u i * p.d j ≠ 0
  hu : dot p.s p.s = 1
  hlen : p.ℓ^2 = dot (weighted p.s p.u p.d) (weighted p.s p.u p.d) -
          (dot p.s (weighted p.s p.u p.d))^2
  hg : gramDet (colX p.s p.w p.u p.d) (colY p.s p.w p.u p.d) =
       gramDet (colX p.s (-p.w) p.u p.d) (colY p.s (-p.w) p.u p.d)
  hplus : ∀ i, dot (p.F i) p.q4 = 4 * p.ℓ *
    ((p.ℓ-p.δ)*colX p.s p.w p.u p.d i + (-p.β)*colY p.s p.w p.u p.d i)
  hminus : ∀ i, dot (p.F i) p.q4 = 4 * p.ℓ *
    ((p.ℓ+p.δ)*colX p.s (-p.w) p.u p.d i + p.β*colY p.s (-p.w) p.u p.d i)

/-- Both signs in (8.12) force Q ≠ 0. -/
theorem Q_nonzero (p : RightFrame) (h : Protected p) : p.q4 ≠ 0 := by
  have hl := length_nonzero p.s p.u p.d p.ℓ h.hs h.hd h.hu h.hlen
  have hn : 4 * p.ℓ ≠ 0 := mul_ne_zero (by norm_num) hl
  obtain ⟨hp,hm⟩ := full_both p.s p.w p.u p.d h.hs h.hd h.hg
  intro hz
  have h₁ : p.ℓ-p.δ=0 := by
    apply And.left (b := -p.β=0)
    apply full_kernel _ _ _ _ hp
    intro i
    apply (mul_eq_zero_iff_left hn).mp
    rw [← h.hplus, hz]
    simp [dot]
  have h₂ : p.ℓ+p.δ=0 := by
    apply And.left (b := p.β=0)
    apply full_kernel _ _ _ _ hm
    intro i
    apply (mul_eq_zero_iff_left hn).mp
    rw [← h.hminus, hz]
    simp [dot]
  apply hl
  linarith

/-- The quartic weight is strictly positive for all protected data. -/
theorem MP_positive (p : RightFrame) (h : Protected p) :
    0 < p.x^2+p.y^2+p.z^2 := by
  by_contra hn
  have hx : p.x = 0 := by
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg p.x,sq_nonneg p.y,sq_nonneg p.z]
  have hy : p.y = 0 := by
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg p.x,sq_nonneg p.y,sq_nonneg p.z]
  have hz : p.z = 0 := by
    apply sq_eq_zero_iff.mp
    linarith [sq_nonneg p.x,sq_nonneg p.y,sq_nonneg p.z]
  apply Q_nonzero p h
  simp [RightFrame.q4, fourQ,hx,hy,hz]

def binaryCubic (a b c d x y : ℝ) : ℝ :=
  a*x^3 + b*x^2*y + c*x*y^2 + d*y^3

/-- Existence on the entire real projective line, with no restriction on
the leading coefficient, and including the identically zero cubic. -/
theorem cubic_has_unit_root (a b c d : ℝ) :
    ∃ x y : ℝ, x^2 + y^2 = 1 ∧ binaryCubic a b c d x y = 0 := by
  let f : ℝ → ℝ := fun t => binaryCubic a b c d (cos t) (sin t)
  have hf : Continuous f := by
    unfold f binaryCubic
    exact (((continuous_const.mul (continuous_cos.pow 3)).add
      ((continuous_const.mul (continuous_cos.pow 2)).mul continuous_sin)).add
      ((continuous_const.mul continuous_cos).mul (continuous_sin.pow 2))).add
      (continuous_const.mul (continuous_sin.pow 3))
  have h₀ : f 0 = a := by simp [f,binaryCubic]
  have hπ : f π = -a := by norm_num [f,binaryCubic]
  have hmem : 0 ∈ f '' Set.Icc 0 π := by
    rcases le_total a 0 with h | h
    · apply intermediate_value_Icc pi_pos.le hf.continuousOn
      rw [h₀,hπ]
      exact ⟨h,neg_nonneg.mpr h⟩
    · apply intermediate_value_Icc' pi_pos.le hf.continuousOn
      rw [h₀,hπ]
      exact ⟨neg_nonpos.mpr h,h⟩
  obtain ⟨t,_,ht⟩ := hmem
  exact ⟨cos t,sin t,cos_sq_add_sin_sq t,ht⟩

/-- Right-side existence given the explicitly stated frame identities.
The selected point is a root of the cubic with positive quartic weight
and a nonzero quaternion, and solves the degree-seven equation too. -/
theorem admissible_real_lift (a b c d : ℝ) (p : ℝ → ℝ → RightFrame)
    (hc : ∀ x y, x^2+y^2=1 → (p x y).R 0 = binaryCubic a b c d x y)
    (hp : ∀ x y, x^2+y^2=1 → Protected (p x y)) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ binaryCubic a b c d x y = 0 ∧
      (p x y).ℓ ≠ 0 ∧ (p x y).q4 ≠ 0 ∧
      0 < (p x y).x^2+(p x y).y^2+(p x y).z^2 ∧
      seventh (p x y).R (p x y).x (p x y).y (p x y).z = 0 := by
  obtain ⟨x,y,hxy,hc0⟩ := cubic_has_unit_root a b c d
  have h := hp x y hxy
  refine ⟨x,y,hxy,hc0,length_nonzero _ _ _ _ h.hs h.hd h.hu h.hlen,
    Q_nonzero _ h,MP_positive _ h,?_⟩
  rw [seventh_factor,hc x y hxy,hc0,zero_mul]

end Right


section Central

/-- Quaternion (a,x,y,z) represents aI+i(xX+yY+zZ). -/
abbrev Quat := ℝ × ℝ × ℝ × ℝ

def qm (u v : Quat) : Quat :=
  let (a,x,y,z) := u
  let (b,r,s,t) := v
  (a*b-x*r-y*s-z*t, a*r+b*x-y*t+z*s,
    a*s+b*y-z*r+x*t, a*t+b*z-x*s+y*r)

theorem qm_assoc (p q r : Quat) : qm (qm p q) r = qm p (qm q r) := by
  rcases p with ⟨a,x,y,z⟩
  rcases q with ⟨b,l,m,n⟩
  rcases r with ⟨c,u,v,w⟩
  simp [qm]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def rotBar (t u x y z : ℝ) : Quat := (t,-u*x,-u*y,-u*z)
def rot (t u x y z : ℝ) : Quat := (t,u*x,u*y,u*z)

theorem conjugate_pair (t u x y z : ℝ)
    (hc : t^2+u^2=1) (hn : x^2+y^2+z^2=1) :
    qm (rotBar t u x y z) (rot t u x y z) = (1,0,0,0) := by
  simp [qm,rotBar,rot]
  refine ⟨?_, by ring, by ring, by ring⟩
  calc
    _ = t^2+u^2*(x^2+y^2+z^2) := by ring
    _ = 1 := by rw [hn, mul_one,hc]

/-- Product formula (9.9), with C = t²-u² and S' = 2tu. -/
theorem right_sandwich (t u x y z a b c : ℝ)
    (hc : t^2+u^2=1) (hn : x^2+y^2+z^2=1) :
    let q := rotBar t u x y z
    let k := x*a+y*b+z*c
    let C := t^2-u^2
    qm (qm q (0,a,b,c)) q =
      (2*t*u*k, a+(C-1)*k*x, b+(C-1)*k*y, c+(C-1)*k*z) := by
  have h₁ : t^2+u^2*(x^2+y^2+z^2)=1 := by rw [hn,mul_one,hc]
  have h₂ : t^2-u^2-1 = -2*u^2 := by linarith
  dsimp
  rw [h₂]
  simp only [qm,rotBar,Prod.mk.injEq]
  refine ⟨by ring, ?_,?_,?_⟩
  · calc
      _ = (t^2+u^2*(x^2+y^2+z^2))*a + -2*u^2*(x*a+y*b+z*c)*x := by ring
      _ = _ := by rw [h₁,one_mul]
  · calc
      _ = (t^2+u^2*(x^2+y^2+z^2))*b + -2*u^2*(x*a+y*b+z*c)*y := by ring
      _ = _ := by rw [h₁,one_mul]
  · calc
      _ = (t^2+u^2*(x^2+y^2+z^2))*c + -2*u^2*(x*a+y*b+z*c)*z := by ring
      _ = _ := by rw [h₁,one_mul]

/-- Conjugation of the sandwich gives C h₀ + S' (n × h₀). -/
theorem right_sandwich_conjugated (t u x y z a b c : ℝ)
    (hc : t^2+u^2=1) (hn : x^2+y^2+z^2=1) :
    let q := rotBar t u x y z
    let C := t^2-u^2
    let S := 2*t*u
    qm (qm q (qm (qm q (0,a,b,c)) q)) (rot t u x y z) =
      (S*(x*a+y*b+z*c), C*a+S*(y*c-z*b),
       C*b+S*(z*a-x*c), C*c+S*(x*b-y*a)) := by
  have hsq : qm (rotBar t u x y z) (rotBar t u x y z) =
      (t^2-u^2, -2*t*u*x,-2*t*u*y,-2*t*u*z) := by
    simp only [qm,rotBar,Prod.mk.injEq]
    refine ⟨?_, by ring, by ring, by ring⟩
    calc
      _ = t^2-u^2*(x^2+y^2+z^2) := by ring
      _ = _ := by rw [hn,mul_one]
  dsimp
  rw [qm_assoc, qm_assoc, conjugate_pair t u x y z hc hn]
  have e : qm (qm (rotBar t u x y z) (0,a,b,c)) (1,0,0,0) =
      qm (rotBar t u x y z) (0,a,b,c) := by simp [qm,rotBar]
  rw [e,← qm_assoc,hsq]
  simp only [qm,Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

/-- Equation fixing z_t² in §9.3, including the double-zero case. -/
theorem perpendicular_choice (x y z a b c r s p : ℝ) :
    ∃ C S : ℝ, C^2+S^2=1 ∧
      (C*a+S*(y*c-z*b))*r + (C*b+S*(z*a-x*c))*s + (C*c+S*(x*b-y*a))*p = 0 := by
  obtain ⟨C,S,hu,he⟩ := circle_choice (a*r+b*s+c*p)
    ((y*c-z*b)*r+(z*a-x*c)*s+(x*b-y*a)*p)
  refine ⟨C,S,hu,?_⟩
  calc
    _ = (a*r+b*s+c*p)*C + ((y*c-z*b)*r+(z*a-x*c)*s+(x*b-y*a)*p)*S := by ring
    _ = 0 := he

/-- Both first-wire junctions in (9.17) with j=t+it, 2t²=1. -/
theorem fixed_first_wire (t : ℝ) (ht : 2*t^2=1) :
    let g : Quat := (1/2,-1/2,-1/2,1/2)
    qm (t,-t,0,0) (t,0,0,t) = g ∧
    qm (qm (0,0,0,1) (t,0,-t,0)) (t,t,0,0) = g := by
  simp only [qm,Prod.mk.injEq]
  exact ⟨⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩,
    ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩⟩

end Central


section GramBridge

/-- The identity on each diagonal entry of (8.6). -/
def phaseLaw (u d : Col) (S C κ : ℝ) : Prop :=
  ∀ i, S * (u i ^ 2 - d i ^ 2) - 2*C*u i*d i = κ

def tot (X Y : Col) : ℝ := dot X X + dot Y Y
def dif (X Y : Col) : ℝ := dot X X - dot Y Y
def mix (X Y : Col) : ℝ := 2 * dot X Y

theorem gram_discriminant (X Y : Col) :
    4 * gramDet X Y = tot X Y ^ 2 - (dif X Y ^ 2 + mix X Y ^ 2) := by
  unfold tot gramDet dif mix
  ring

/-- Equal Gram-vector lengths from the phase identity alone, without
appealing to singular values. This discharges the common spectrum input to
full_both in the signed frame. -/
theorem cartan_gram_equal (s w u d : Col) (S C κ : ℝ)
    (h : phaseLaw u d S C κ) (hsc : S^2+C^2=1)
    (hu : dot s s=1) (hw : dot w w=1) (ho : dot s w=0) :
    gramDet (colX s w u d) (colY s w u d) =
       gramDet (colX s (-w) u d) (colY s (-w) u d) := by
  let X := colX s w u d
  let Y := colY s w u d
  let U := colX s (-w) u d
  let V := colY s (-w) u d
  have ht : tot X Y = tot U V := by
    simp only [tot,dot, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [X,Y,U,V,colX,colY, Pi.neg_apply]
    ring
  have h₀ : S * (dif X Y + dif U V) + C * (mix X Y + mix U V) = 0 := by
    calc
      _ = 2 * κ * (dot s s - dot w w) := by
        simp only [dif,mix,dot, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← h i]
        simp only [X,Y,U,V,colX,colY,Pi.neg_apply]
        ring
      _ = 0 := by rw [hu,hw]; ring
  have h₁ : S * (mix X Y - mix U V) - C * (dif X Y - dif U V) = 0 := by
    calc
      _ = 4 * κ * dot s w := by
        simp only [dif,mix,dot, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← h i]
        simp only [X,Y,U,V,colX,colY,Pi.neg_apply]
        ring
      _ = 0 := by rw [ho]; ring
  let Δ := (dif X Y ^ 2 + mix X Y ^ 2) - (dif U V ^ 2 + mix U V ^ 2)
  have hs : S * Δ = 0 := by
    calc
      _ = (dif X Y - dif U V) * (S * (dif X Y + dif U V) + C * (mix X Y + mix U V)) +
          (mix X Y + mix U V) * (S * (mix X Y - mix U V) - C * (dif X Y - dif U V)) := by
            unfold Δ;ring
      _ = 0 := by rw [h₀,h₁];ring
  have hc : C * Δ = 0 := by
    calc
      _ = (mix X Y - mix U V) * (S * (dif X Y + dif U V) + C * (mix X Y + mix U V)) -
          (dif X Y + dif U V) * (S * (mix X Y - mix U V) - C * (dif X Y - dif U V)) := by
            unfold Δ;ring
      _ = 0 := by rw [h₀,h₁];ring
  have hΔ : Δ = 0 := by
    calc
      Δ = (S^2+C^2)*Δ := by rw [hsc,one_mul]
      _ = S*(S*Δ)+C*(C*Δ) := by ring
      _ = 0 := by rw [hs,hc];ring
  change gramDet X Y = gramDet U V
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [gram_discriminant, gram_discriminant,ht, sub_eq_zero.mp hΔ]

end GramBridge

section ProjectionBridge

/-- Dot products for normalized and orthogonal real columns s,w.
The equation ℓw+βs=v is (8.9) written in the F frame. -/
theorem column_projected_length (v s w : Col) (ℓ β : ℝ)
    (hs : dot s s = 1) (hw : dot w w = 1) (ho : dot s w = 0)
    (he : ∀ i, v i = ℓ*w i + β*s i) :
    ℓ^2 = dot v v - (dot s v)^2 := by
  have ha : dot s v = β := by
    calc
      dot s v = ∑ i, (ℓ*(s i*w i) + β*(s i*s i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he i]
        ring
      _ = ℓ*dot s w + β*dot s s := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
      _ = β := by rw [ho,hs]; ring
  have hb : dot v v = ℓ^2+β^2 := by
    calc
      dot v v = ∑ i, (ℓ^2*(w i*w i) + 2*ℓ*β*(s i*w i) + β^2*(s i*s i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [he i]
        ring
      _ = ℓ^2*dot w w + 2*ℓ*β*dot s w + β^2*dot s s := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,dot]
      _ = ℓ^2+β^2 := by rw [hw,ho,hs]; ring
  rw [ha,hb]
  ring

/-- A cofactor identity which does not divide by any dᵢ. -/
theorem weighted_contract (s u d : Col) (i : Fin 4) :
    weighted s u d i * d i = (d 0 * d 1 * d 2 * d 3) * (s i * u i) := by
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
    revert i
    decide
  rcases hi with rfl | rfl | rfl | rfl <;> simp [weighted] <;> ring

/-- The two sign choices in (8.12) follow algebraically from just the
one expression in (8.11) and the cofactor relation. -/
theorem right_both_signs (s u d w δ β ℓ : ℝ)
    (h : (ℓ*w + β*s)*d = δ*(s*u)) :
    let m := (ℓ^2-δ^2)*(s*u)-β*(ℓ*w*u-δ*s*d)
    m = ℓ*((ℓ-δ)*(s*u+w*d) + (-β)*(-s*d+w*u)) ∧
    m = ℓ*((ℓ+δ)*(s*u-w*d) + β*(-s*d-w*u)) := by
  intro m
  constructor
  · calc
      m = ℓ*((ℓ-δ)*(s*u+w*d)+(-β)*(-s*d+w*u)) -
          (ℓ-δ)*((ℓ*w+β*s)*d-δ*(s*u)) := by unfold m; ring
      _ = _ := by rw [h];ring
  · calc
      m = ℓ*((ℓ+δ)*(s*u-w*d)+β*(-s*d-w*u)) +
          (ℓ+δ)*((ℓ*w+β*s)*d-δ*(s*u)) := by unfold m; ring
      _ = _ := by rw [h];ring

/-- Stronger, earlier entry point for the right-side nonvanishing proof.
The Gram equality, norm of P, and two signed column equations no longer appear as
assumptions. A single Q identity, expressed in F coordinates, is required. -/
structure Projected (p : RightFrame) : Prop where
  hs : ∀ i, p.s i ≠ 0
  hd : ∀ i j, i ≠ j → p.d i * p.u j - p.u i * p.d j ≠ 0
  hu : dot p.s p.s = 1
  hw : dot p.w p.w = 1
  ho : dot p.s p.w = 0
  hproj : ∀ i, weighted p.s p.u p.d i = p.ℓ*p.w i + p.β*p.s i
  hδ : p.δ = p.d 0 * p.d 1 * p.d 2 * p.d 3
  hp : ∃ S C κ, phaseLaw p.u p.d S C κ ∧ S^2+C^2=1
  hq : ∀ i, dot (p.F i) p.q4 = 4 *
    ((p.ℓ^2-p.δ^2)*(p.s i*p.u i)-p.β*(p.ℓ*p.w i*p.u i-p.δ*p.s i*p.d i))

theorem protected_of_projected (p : RightFrame) (h : Projected p) : Protected p := by
  have hh : ∀ i, (p.ℓ*p.w i + p.β*p.s i)*p.d i = p.δ*(p.s i*p.u i) := by
    intro i
    rw [← h.hproj i, h.hδ]
    exact weighted_contract _ _ _ _
  obtain ⟨S,C,κ,hp,hsc⟩ := h.hp
  refine ⟨h.hs,h.hd,h.hu,column_projected_length _ _ _ _ _ h.hu h.hw h.ho h.hproj,
          cartan_gram_equal _ _ _ _ S C κ hp hsc h.hu h.hw h.ho,?_,?_⟩
  · intro i
    rw [h.hq i,(right_both_signs _ _ _ _ _ _ _ (hh i)).1]
    unfold colX colY
    ring
  · intro i
    rw [h.hq i,(right_both_signs _ _ _ _ _ _ _ (hh i)).2]
    simp only [colX,colY,Pi.neg_apply]
    ring

end ProjectionBridge


/-- Stronger version of admissible_real_lift, with earlier hypotheses. -/
theorem admissible_of_projected (a b c d : ℝ) (p : ℝ → ℝ → RightFrame)
    (hc : ∀ x y, x^2+y^2=1 → (p x y).R 0 = binaryCubic a b c d x y)
    (hp : ∀ x y, x^2+y^2=1 → Projected (p x y)) :
    ∃ x y : ℝ, x^2+y^2=1 ∧ binaryCubic a b c d x y = 0 ∧
      (p x y).ℓ ≠ 0 ∧ (p x y).q4 ≠ 0 ∧
      0 < (p x y).x^2+(p x y).y^2+(p x y).z^2 ∧
      seventh (p x y).R (p x y).x (p x y).y (p x y).z = 0 :=
  admissible_real_lift a b c d p hc
    (fun x y hxy => protected_of_projected _ (hp x y hxy))


section QuaternionBridge

/-- Three coordinates of vec(conj(a)ν) with negative cross product in qm. -/
def skew (a ν : Col) (i j k : Fin 4) :=
  a 0 * ν i - ν 0 * a i + a j * ν k - a k * ν j

/-- A three-row minor of [R,a,ν]. -/
def det3 (R a ν : Col) (i j k : Fin 4) :=
  R i*(a j*ν k - a k*ν j) - R j*(a i*ν k - a k*ν i) + R k*(a i*ν j - a j*ν i)

def Plane (R a ν : Col) := ∀ i j k, det3 R a ν i j k = 0

/-- The coplanar quaternion identity between (8.10) and (8.11). This
includes the linearly dependent case of a,ν without a division. -/
theorem quaternion_plane (R a ν : Col) (h : Plane R a ν) (i : Fin 4) :
    fourQ R (-4*skew a ν 1 2 3) (-4*skew a ν 2 3 1) (-4*skew a ν 3 1 2) i =
        4 * (dot ν R * a i - dot a R * ν i) := by
  let err : Col := ![det3 R a ν 1 2 3,-det3 R a ν 0 2 3,
    det3 R a ν 0 1 3,-det3 R a ν 0 1 2]
  have herr : err i = 0 := by
    have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by revert i;decide
    rcases hi with rfl | rfl | rfl | rfl <;> simp [err] <;> apply h
  calc
    _ = 4 * (dot ν R * a i - dot a R * ν i + err i) := by
      have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := (by decide : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3) i
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [err,det3,dot,Fin.sum_univ_four,fourQ,skew] <;> ring
    _ = _ := by rw [herr,add_zero]

/-- Frame-coordinate version of the first identity in (8.11), derived from
the vector in (8.10), plane minors, and the scalar projections. -/
theorem projected_q (p : RightFrame) (a ν : Col)
    (ha : ∀ i, dot (p.F i) a = p.s i*p.u i)
    (hv : ∀ i, dot (p.F i) ν = p.ℓ*p.w i*p.u i - p.δ*p.s i*p.d i)
    (hR : dot ν p.R = p.ℓ^2 - p.δ^2) (hβ : dot a p.R = p.β)
    (h : Plane p.R a ν) (hx : p.x = -4*skew a ν 1 2 3)
    (hy : p.y = -4*skew a ν 2 3 1) (hz : p.z = -4*skew a ν 3 1 2)
    (i : Fin 4) :
    dot (p.F i) p.q4 = 4 *
    ((p.ℓ^2-p.δ^2)*(p.s i*p.u i)-p.β*(p.ℓ*p.w i*p.u i-p.δ*p.s i*p.d i)) := by
  calc
    _ = 4 * (dot ν p.R * dot (p.F i) a - dot a p.R * dot (p.F i) ν) := by
      unfold RightFrame.q4
      rw [hx,hy,hz]
      change (∑ j, p.F i j * _) = 4 * (dot ν p.R * (∑ j, p.F i j * a j) -
        dot a p.R * (∑ j, p.F i j * ν j))
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [quaternion_plane _ _ _ h j]
      ring
    _ = _ := by rw [ha i, hv i, hR, hβ]

/-- The phase relation in (8.6) follows from Im(zᵢ²) being constant. -/
theorem phase_law_rotated (u d : Col) (a b κ : ℝ)
    (hc : a^2+b^2=1)
    (h : ∀ i, 2 * (a*u i+b*d i) * (b*u i-a*d i) = κ) :
    phaseLaw u d (2*a*b) (a^2-b^2) κ ∧ (2*a*b)^2 + (a^2-b^2)^2 = 1 := by
  constructor
  · intro i
    rw [← h i]
    ring
  · calc
      _ = (a^2+b^2)^2 := by ring
      _ = 1 := by rw [hc,one_pow]

end QuaternionBridge


/-- An entry point using (8.10) and coplanarity in place of (8.11). -/
theorem projected_of_plane (p : RightFrame) (a ν : Col)
    (hs : ∀ i, p.s i ≠ 0)
    (hd : ∀ i j, i ≠ j → p.d i * p.u j - p.u i * p.d j ≠ 0)
    (hu : dot p.s p.s = 1) (hw : dot p.w p.w = 1) (ho : dot p.s p.w = 0)
    (hproj : ∀ i, weighted p.s p.u p.d i = p.ℓ*p.w i + p.β*p.s i)
    (hδ : p.δ = p.d 0 * p.d 1 * p.d 2 * p.d 3)
    (hp : ∃ S C κ, phaseLaw p.u p.d S C κ ∧ S^2+C^2=1)
    (ha : ∀ i, dot (p.F i) a = p.s i*p.u i)
    (hv : ∀ i, dot (p.F i) ν = p.ℓ*p.w i*p.u i - p.δ*p.s i*p.d i)
    (hR : dot ν p.R = p.ℓ^2 - p.δ^2) (hβ : dot a p.R = p.β)
    (h : Plane p.R a ν) (hx : p.x = -4*skew a ν 1 2 3)
    (hy : p.y = -4*skew a ν 2 3 1) (hz : p.z = -4*skew a ν 3 1 2) :
    Projected p :=
  ⟨hs,hd,hu,hw,ho,hproj,hδ,hp,projected_q p a ν ha hv hR hβ h hx hy hz⟩

/-- The diagonal protected phase law has nonzero common constant.
A zero constant would force any two distinct phase vectors to be
orthogonal. The first three vectors already contradict this. -/
theorem phase_nonzero (u d : Col) (S C κ : ℝ)
    (h : phaseLaw u d S C κ) (hsc : S^2+C^2=1)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0) : κ ≠ 0 := by
  intro hk
  subst κ
  have ho : ∀ i j, i ≠ j → u i * u j + d i * d j = 0 := by
    intro i j hij
    apply (mul_eq_zero_iff_left (hd i j hij)).mp
    let k := (d i*u j-u i*d j)*(u i*u j+d i*d j)
    have hs : S*k=0 := by
      calc
        _ = u i*d i*(S*(u j^2-d j^2)-2*C*u j*d j) -
            u j*d j*(S*(u i^2-d i^2)-2*C*u i*d i) := by unfold k;ring
        _ = 0 := by rw [h i,h j];ring
    have hc : C*k=0 := by
      calc
        _ = ((u i^2-d i^2)*(S*(u j^2-d j^2)-2*C*u j*d j) -
             (u j^2-d j^2)*(S*(u i^2-d i^2)-2*C*u i*d i))/2 := by unfold k;ring
        _ = 0 := by rw [h i,h j];ring
    calc
      _ = (S^2+C^2)*k := by rw [hsc,one_mul]
      _ = S*(S*k)+C*(C*k) := by ring
      _ = 0 := by rw [hs,hc];ring
  have h02 := ho 0 2 (by decide)
  have h12 := ho 1 2 (by decide)
  have h01 := hd 0 1 (by decide)
  have hu : u 2 = 0 := by
    apply (mul_eq_zero_iff_left h01).mp
    calc
      _ = d 0*(u 1*u 2+d 1*d 2) - d 1*(u 0*u 2+d 0*d 2) := by ring
      _ = 0 := by rw [h02,h12];ring
  have hv : d 2 = 0 := by
    apply (mul_eq_zero_iff_left h01).mp
    calc
      _ = u 1*(u 0*u 2+d 0*d 2) - u 0*(u 1*u 2+d 1*d 2) := by ring
      _ = 0 := by rw [h02,h12];ring
  exact hd 0 2 (by decide) (by rw [hu,hv];ring)

/-- The linear identity after (8.9) yields the required plane even when
sin(2φ) vanishes, because κ is nonzero on the protected data. -/
theorem plane_of_phase (R a ν u d : Col) (S C κ β δ : ℝ)
    (h : phaseLaw u d S C κ) (hsc : S^2+C^2=1)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (he : ∀ i, κ*R i=S*(ν i+β*a i)-2*δ*C*a i) :
    Plane R a ν := by
  intro i j k
  apply (mul_eq_zero_iff_left (phase_nonzero u d S C κ h hsc hd)).mp
  unfold det3
  rw [mul_add,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,he i,he j,he k]
  ring

end SU8.Junction
