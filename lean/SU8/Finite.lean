import SU8.ChartRaw
import SU8.Plane
/-! The 648-by-3 finite projection in the actual target chart. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation SU8.Polar
open SU8.Physical SU8.Plane SU8.ParamLine SU8.ChartRaw SU8.Elimination
open scoped Polynomial
noncomputable section
namespace SU8.Finite
variable {U : M8} {E : Triple}

abbrev dir (U : M8) := line (vX U) (vZ U)
def first (U : M8) (t : ℝ) (z : Option ℝ) := top U t (dir U t z)
def cross (U : M8) (t : ℝ) (z : Option ℝ) := low U t (dir U t z)
def b (U : M8) (t : ℝ) (z : Option ℝ) := ((first U t z)^3).trace.re
def w (U : M8) (E : Triple) (t : ℝ) (z : Option ℝ) := squared E (cross U t z)

structure Forms (U : M8) (E : Triple) where
  f : ℕ → ℝ[X]
  g : ℕ → ℝ[X]
  df : weighted 3 f
  dg : weighted 72 g
  ef : ∀ t z, b U t z = atLine 3 (specialize f t) z
  eg : ∀ t z, w U E t z = atLine 72 (specialize g t) z

theorem build (U : M8) (E : Triple) : Nonempty (Forms U E) := by
  have ht : Graded.M 1 (first U) := graded _ _ (top U) (fun v => (quadratic U v).1)
  have hk : Graded.M 1 (cross U) := graded _ _ (low U) (fun v => (quadratic U v).2)
  obtain ⟨f,hf,h⟩ := ht.cubic.forms
  obtain ⟨g,hg,k⟩ := (hk.squared E).forms
  exact ⟨f,g,hf,hg,h,k⟩

def transversal (U : M8) := delta (vX U) (vZ U) ≠ 0

theorem scale_swap {t : ℝ} (ht : t ≠ 0) (a : ℝ) :
    a*(1+(-t⁻¹)^2) = (t⁻¹)^2 * (a*(1+t^2)) := by field_simp;left;ring

theorem same_input {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    dir U (-t⁻¹) (some u) = dir U t (some ((-(t⁻¹)^2)*u)) := by
  have h := reverse_finite (vX U) (vZ U) ht ((-(t⁻¹)^2)*u)
  rwa [show -(t^2)*(-(t⁻¹)^2*u)=u by field_simp,neg_div,one_div] at h


theorem reversal (hu : Un U) (hd : transversal U) (E : Triple)
    {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    let z := some ((-(t⁻¹)^2)*u)
    b U (-t⁻¹) (some u) = (-1*(t⁻¹)^(2*3))*b U t z ∧
    w U E (-t⁻¹) (some u) = (1*(t⁻¹)^(2*72))*w U E t z := by
  let z := some ((-(t⁻¹)^2)*u)
  obtain ⟨x,a,_,he,_⟩ := unit_direction hd t z
  have hy : (x,y (-t⁻¹)) = revY (x,y t) := Prod.ext rfl (Subtype.ext (y_swap ht))
  have hh := trace_cube_swap (rotated_unit hu (x,y t))
    ((obs_rotated U _).trans (blocks U _))
  change dir U t z = a • x.val at he
  dsimp only [b,w,first,cross]
  rw [same_input ht,he,top_scale,top_scale,low_scale,low_scale,hy,
    (flip_y _ _).1,(flip_y _ _).2.2,trace_cube_smul,trace_cube_smul,hh,
    squared_reverse_smul,squared_smul,scale_swap ht,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.neg_re]
  constructor <;> ring

def projection (D : Forms U E) := (syl 3 72 D.f D.g).det
def verticalTest {K : Type} [Field K] (d : ℕ) (f : ℕ → K[X]) :=
  (syl (2*d) (4*d) (f 0).coeff (f d).coeff).det

theorem regularSlice {K : Type} [Field K] {d : ℕ} {f : ℕ → K[X]}
    (hf : weighted d f) (hd : 0 < d) (hv : verticalTest d f ≠ 0) (t : K) :
    slice d (specialize f t) ≠ 0 := no_zero_slice hf hd hv t

theorem genericHit {d e : ℕ} {f g : ℕ → ℝ[X]} (hd : 0 < d) (he : 0 < e)
    (hf : weighted d f) (hv : verticalTest d f ≠ 0)
    (hn : (syl d e f g).det.eval 0 ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (z : Option ℝ)
    (h0 : atLine d (specialize f t) z = 0)
    (h1 : atLine e (specialize g t) z = 0) :
    t ∈ positiveRoots (syl d e f g).det ∧ z ∈ projectiveRoots d (specialize f t) ∧
    (projectiveRoots d (specialize f t)).card ≤ d := by
  have hpos : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    intro hz
    subst t
    apply hn
    rw [specialize_det]
    exact common_root hd he z h0 h1
  exact hits hd he hf hv hn hpos z h0 h1

def vertical (D : Forms U E) := verticalTest 3 D.f
theorem output_count (hu : Un U) (hd : transversal U) (D : Forms U E)
    (hn : (projection D).eval 0 ≠ 0) : (positiveRoots (projection D)).card ≤ 648 :=
  result_count D.df D.dg hn
    (Graded.coeff_covariance D.ef (fun _ ht u => (reversal hu hd E ht u).1))
    (Graded.coeff_covariance D.eg (fun _ ht u => (reversal hu hd E ht u).2))


theorem scale_ne (E : Triple) (T : M4) {a : ℝ} (ha : a ≠ 0) :
    Pass E ((a:ℂ) • T) ↔ Pass E T := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · have h := pass_scale E T (neg_pos.mpr hn)
    rw [Pass,squared_smul,P₀_smul,P₁_smul,q_smul] at h ⊢
    simpa only [show (-a)^72=a^72 by ring,show (-a)^36=a^36 by ring,
      show (-a)^34=a^34 by ring,show (-a)^4=a^4 by ring] using h
  · exact pass_scale E T hp

def inputs (D : Forms U E) (t : ℝ) := projectiveRoots 3 (specialize D.f t)

theorem input_count (D : Forms U E) (hv : vertical D ≠ 0) (t : ℝ) :
    (inputs D t).card ≤ 3 :=
  by
  have hh := regularSlice D.df (by decide)
  exact projective_count (hh hv t)

theorem candidate (hu : Un U) (hd : transversal U) (reg : Regular U) (D : Forms U E)
    (hv : vertical D ≠ 0) (hn : (projection D).eval 0 ≠ 0) :
    ∃ t ∈ positiveRoots (projection D), ∃ z ∈ inputs D t, Pass E (cross U t z) := by
  obtain ⟨t,x,ht,hb,hk⟩ := ParamLine.success hu reg E
  have hm := moment hu x.val t
  have he : top U t x.val = ((1*(1+t^2):ℝ):ℂ) • H U (x,y t) := by
    simpa using top_scale U x t 1
  rw [he,trace_smul,hb.1,smul_zero,Complex.zero_re] at hm
  obtain ⟨z,c,hc,hx⟩ := parametrize hd t x hm.symm
  change dir U t z = c • x.val at hx
  have hb' : atLine 3 (specialize D.f t) z = 0 := by
    rw [← D.ef,b,first,hx,top_scale,trace_cube_smul,hb.2,mul_zero,Complex.zero_re]
  have hp : Pass E (cross U t z) := by
    rw [cross,hx,low_scale,scale_ne E _ (mul_ne_zero hc (by positivity))]
    exact hk
  have hw : atLine 72 (specialize D.g t) z = 0 := by rw [← D.eg]; exact hp.1
  have hit := genericHit (f := D.f) (g := D.g) (d := 3) (e := 72) (by decide) (by decide) D.df hv hn ht z hb' hw
  exact ⟨t,hit.1,z,hit.2.1,hp⟩

theorem finite_selection (hu : Un U) (E : Triple) :
    ∃ D : Forms U E, transversal U → Regular U → vertical D ≠ 0 →
      (projection D).eval 0 ≠ 0 →
      (positiveRoots (projection D)).card ≤ 648 ∧ (∀ t, (inputs D t).card ≤ 3) ∧
      ∃ t ∈ positiveRoots (projection D), ∃ z ∈ inputs D t, Pass E (cross U t z) := by
  obtain ⟨D⟩ := build U E
  exact ⟨D,fun hd reg hv hn => ⟨output_count hu hd D hn,input_count D hv,
    candidate hu hd reg D hv hn⟩⟩

