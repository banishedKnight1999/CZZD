import SU8.Polar
import SU8.Elimination
/-! Bivariate degree accounting with explicit evaluation at infinity. -/
open Matrix SU8.Marker SU8.Elimination SU8.Polar
open scoped Polynomial
noncomputable section
namespace SU8.Graded
open SU8.Polar.Pair
abbrev Poly2 := ℝ[X][X]
abbrev Line := Option ℝ
def ev (d : ℕ) (t : ℝ) : Line → Poly2 → ℝ
  | none, p => (p.coeff d).eval t
  | some x, p => (p.eval (Polynomial.C x)).eval t

def Bound (d : ℕ) (p : Poly2) := p.natDegree ≤ d ∧
  ∀ i, (p.coeff i).natDegree ≤ 2*d+2*i

variable {d e a b : ℕ}
open Polynomial Finset in
theorem Bound.mul {p q : Poly2} (hp : Bound d p) (hq : Bound e q) : Bound (d+e) (p*q) := by
  refine ⟨natDegree_mul_le_of_le hp.1 hq.1,fun i => ?_⟩
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have he := Finset.mem_antidiagonal.mp hj
  apply le_trans (natDegree_mul_le_of_le (hp.2 j.1) (hq.2 j.2))
  omega

open Polynomial in
theorem Bound.add {p q : Poly2} (hp : Bound d p) (hq : Bound d q) : Bound d (p+q) := by
  refine ⟨by simpa using natDegree_add_le_of_le hp.1 hq.1,fun i => ?_⟩
  rw [coeff_add]
  simpa using natDegree_add_le_of_le (hp.2 i) (hq.2 i)

open Polynomial in
theorem Bound.sub {p q : Poly2} (hp : Bound d p) (hq : Bound d q) : Bound d (p-q) := by
  refine ⟨by simpa using natDegree_sub_le_of_le hp.1 hq.1,fun i => ?_⟩
  rw [coeff_sub]
  simpa using natDegree_sub_le_of_le (hp.2 i) (hq.2 i)

def R (d : ℕ) (f : ℝ → Line → ℝ) := ∃ p : Poly2, Bound d p ∧ ∀ t x, f t x = ev d t x p
def Zc (d : ℕ) (f : ℝ → Line → ℂ) := R d (fun t x => (f t x).re) ∧ R d (fun t x => (f t x).im)
def M {n : ℕ} (d : ℕ) (A : ℝ → Line → CM n) := ∀ i j, Zc d (fun t x => A t x i j)
def MP {n : ℕ} (d e : ℕ) (A : ℝ → Line → CM n × CM n) :=
  M d (fun t x => (A t x).1) ∧ M e (fun t x => (A t x).2)
def RP (d e : ℕ) (f : ℝ → Line → ℝ × ℝ) :=
  R d (fun t x => (f t x).1) ∧ R e (fun t x => (f t x).2)

variable {f g : ℝ → Line → ℝ}
open Polynomial in
theorem R.const (a : ℝ) : R 0 (fun _ _ => a) := by
  refine ⟨C (C a),⟨by simp, fun i => ?_⟩,fun t x => ?_⟩
  · rw [coeff_C]; split <;> simp
  · cases x <;> simp [ev]

theorem R.zero : R d (fun _ _ => 0) :=
  ⟨0,⟨by simp,fun _ => by simp⟩,fun t x => by cases x <;> simp [ev]⟩
theorem R.add (hf : R d f) (hg : R d g) : R d (fun t x => f t x + g t x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p+q,hp.add hq,fun t x => by cases x <;> simp [h,k,ev]⟩
theorem R.sub (hf : R d f) (hg : R d g) : R d (fun t x => f t x - g t x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p-q,hp.sub hq,fun t x => by cases x <;> simp [h,k,ev]⟩
theorem R.mul (hf : R d f) (hg : R e g) : R (d+e) (fun t x => f t x * g t x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,k⟩ := hg
  exact ⟨p*q,hp.mul hq,fun t x => by cases x <;>
    simp [h,k,ev,Polynomial.coeff_mul_of_natDegree_le hp.1 hq.1]⟩
theorem R.neg (hf : R d f) : R d (fun t x => - f t x) := by
  simpa using R.zero.sub hf
theorem R.div (hf : R d f) (c : ℝ) : R d (fun t x => f t x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (R.const c⁻¹)
theorem R.sq (hf : R d f) : R (d+d) (fun t x => (f t x)^2) := by
  simpa only [pow_two] using hf.mul hf
theorem R.sum {n : ℕ} {F : Fin n → ℝ → Line → ℝ} (h : ∀ i, R d (F i)) :
    R d (fun t x => ∑ i, F i t x) := by
  unfold R at h
  choose p hd hp using h
  refine ⟨∑ i, p i,⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => (hd i).1),?_⟩,?_⟩
  · intro i
    rw [Polynomial.finset_sum_coeff]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => (hd j).2 i)
  · intro t x
    cases x <;> simp only [hp,ev,Polynomial.finset_sum_coeff,Polynomial.eval_finset_sum]


variable {z w : ℝ → Line → ℂ}
theorem Zc.const (a : ℂ) : Zc 0 (fun _ _ => a) := ⟨R.const _,R.const _⟩
theorem Zc.real (hf : R d f) : Zc d (fun t x => (f t x : ℂ)) := ⟨hf,R.zero⟩
theorem Zc.add (hz : Zc d z) (hw : Zc d w) : Zc d (fun t x => z t x + w t x) :=
  ⟨hz.1.add hw.1,hz.2.add hw.2⟩
theorem Zc.sub (hz : Zc d z) (hw : Zc d w) : Zc d (fun t x => z t x - w t x) :=
  ⟨hz.1.sub hw.1,hz.2.sub hw.2⟩
theorem Zc.mul (hz : Zc d z) (hw : Zc e w) : Zc (d+e) (fun t x => z t x * w t x) :=
  ⟨(hz.1.mul hw.1).sub (hz.2.mul hw.2),(hz.1.mul hw.2).add (hz.2.mul hw.1)⟩
theorem Zc.star (hz : Zc d z) : Zc d (fun t x => star (z t x)) := ⟨hz.1,hz.2.neg⟩
theorem Zc.sum {n : ℕ} {F : Fin n → ℝ → Line → ℂ} (h : ∀ i, Zc d (F i)) :
    Zc d (fun t x => ∑ i, F i t x) := by
  unfold Zc
  simp only [Complex.re_sum, Complex.im_sum]
  exact ⟨R.sum (F := fun i t x => (F i t x).re) (fun i => (h i).1),
    R.sum (F := fun i t x => (F i t x).im) (fun i => (h i).2)⟩

variable {n : ℕ} {A B : ℝ → Line → CM n}
theorem M.const (a : CM n) : M 0 (fun _ _ => a) := fun _ _ => Zc.const _
theorem M.add (ha : M d A) (hb : M d B) : M d (fun t x => A t x + B t x) :=
  fun i j => (ha i j).add (hb i j)
theorem M.sub (ha : M d A) (hb : M d B) : M d (fun t x => A t x - B t x) :=
  fun i j => (ha i j).sub (hb i j)
theorem M.smul (ha : M d A) (hz : Zc e z) : M (e+d) (fun t x => z t x • A t x) :=
  fun i j => hz.mul (ha i j)
theorem M.adj (ha : M d A) : M d (fun t x => (A t x)ᴴ) := fun i j => (ha j i).star
theorem M.tr (ha : M d A) : M d (fun t x => (A t x)ᵀ) := fun i j => ha j i
theorem M.mul (ha : M d A) (hb : M e B) : M (d+e) (fun t x => A t x * B t x) := by
  intro i j
  exact Zc.sum (F := fun k t x => A t x i k * B t x k j) (fun k => (ha i k).mul (hb k j))
theorem M.trace (ha : M d A) : Zc d (fun t x => (A t x).trace) :=
  Zc.sum (F := fun i t x => A t x i i) (fun i => ha i i)
variable {X Y : ℝ → Line → CM n × CM n}
theorem MP.mul (hx : MP 6 4 X) (hy : MP 6 4 Y) (hf : R 4 f) :
    MP 12 10 (fun t x => Pair.mul (f t x) (X t x) (Y t x)) :=
  ⟨(hx.1.mul hy.1).add ((hx.2.mul hy.2).smul (Zc.real hf)),
    (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩
theorem MP.adj (hx : MP d e X) : MP d e (fun t x => Pair.adj (X t x)) := ⟨hx.1.adj,hx.2.adj⟩
theorem MP.sub (hx : MP d e X) (hy : MP d e Y) : MP d e (fun t x => X t x - Y t x) :=
  ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩
theorem M.bil (E : Triple) {A B : ℝ → Line → M4} (ha : M d A) (hb : M e B) :
    M (d+e) (fun t x => Pair.bil E (A t x) (B t x)) := fun i j =>
  by
    simpa only [zero_add,add_zero] using (Zc.const (1/4:ℂ)).mul (((((M.const (E j)ᴴ).mul ha.tr).mul (M.const (E i))).mul hb).trace)
theorem MP.compress (E : Triple) {X : ℝ → Line → M4 × M4} (hx : MP 3 1 X) (hf : R 4 f) :
    MP 6 4 (fun t x => Pair.compress E (f t x) (X t x)) :=
  ⟨(M.bil E hx.1 hx.1).add ((M.bil E hx.2 hx.2).smul (Zc.real hf)),
    (M.bil E hx.1 hx.2).add (M.bil (d := 1) (e := 3) E hx.2 hx.1)⟩
theorem MP.gram {X : ℝ → Line → M3 × M3} (hx : MP 6 4 X) (hf : R 4 f) (i j : Fin 3) :
    RP 12 10 (fun t x => Pair.gram (f t x) (X t x) i j) := by
  have h := (hx.mul hx.adj hf).sub (hx.adj.mul hx hf)
  exact ⟨(h.1 i j).1,(h.2 i j).1⟩


variable {u v : ℝ → Line → ℝ × ℝ}
theorem RP.add (hu : RP d e u) (hv : RP d e v) : RP d e (fun t x => u t x + v t x) :=
  ⟨hu.1.add hv.1,hu.2.add hv.2⟩
theorem RP.sub (hu : RP d e u) (hv : RP d e v) : RP d e (fun t x => u t x - v t x) :=
  ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩
theorem RP.times (hu : RP (e+2) e u) (hv : RP (b+2) b v) (hf : R 4 f) :
    RP (e+b+2+2) (e+b+2) (fun t x => Pair.times (f t x) (u t x) (v t x)) := by
  have h0 := hu.1.mul hv.1
  have h1 := (hf.mul hu.2).mul hv.2
  have h2 := hu.1.mul hv.2
  have h3 := hu.2.mul hv.1
  rw [show e+2+(b+2)=e+b+2+2 by omega] at h0
  rw [show 4+e+b=e+b+2+2 by omega] at h1
  rw [show e+2+b=e+b+2 by omega] at h2
  rw [show e+(b+2)=e+b+2 by omega] at h3
  exact ⟨h0.add h1,h2.add h3⟩
theorem MP.det {X : ℝ → Line → M3 × M3} (hx : MP 6 4 X) (hf : R 4 f) :
    RP 36 34 (fun t x => Pair.determinant (f t x) (Pair.gram (f t x) (X t x))) := by
  have h (i j k : Fin 3) := ((hx.gram hf 0 i).times (hx.gram hf 1 j) hf).times
    (hx.gram hf 2 k) hf
  exact (((((h 0 1 2).sub (h 0 2 1)).sub (h 1 0 2)).add (h 1 2 0)).add
    (h 2 0 1)).sub (h 2 1 0)

variable {K : ℝ → Line → M4}
theorem M.D (hk : M 1 K) : M 2 (fun t x => Polar.D (K t x)) := hk.adj.mul hk
theorem M.s (hk : M 1 K) : R 2 (fun t x => Polar.s (K t x)) := hk.D.trace.1.div 2
theorem M.q (hk : M 1 K) : R 4 (fun t x => Polar.q (K t x)) := by
  simp only [Polar.q, pow_two (Polar.D _)]
  exact (hk.s.sq.div 2).sub ((hk.D.mul hk.D).trace.1.div 4)
theorem M.L (hk : M 1 K) : M 3 (fun t x => Polar.L (K t x) 0) :=
  hk.mul (((M.const 1).smul (Zc.real (hk.s.add (R.zero)))).sub hk.D)
theorem M.reduced (E : Triple) (hk : M 1 K) : RP 36 34 (fun t x => Polar.reduced E (K t x)) := by
  have hx : MP 3 1 (fun t x => (Polar.L (K t x) 0, K t x)) := ⟨hk.L,hk⟩
  exact (hx.compress E hk.q).det hk.q
theorem M.squared (E : Triple) (hk : M 1 K) : R 72 (fun t x => Polar.squared E (K t x)) := by
  have hr := hk.reduced E
  exact hr.1.sq.sub (hk.q.mul hr.2.sq)

theorem M.cubic (hk : M 1 K) : R 3 (fun t x => ((K t x)^3).trace.re) := by
  simpa only [pow_succ,pow_zero,one_mul] using ((hk.mul hk).mul hk).trace.1

theorem R.forms (hf : R d f) :
    ∃ p : ℕ → ℝ[X], weighted d p ∧
      ∀ t x, f t x = atLine d (specialize p t) x := by
  obtain ⟨p,hp,h⟩ := hf
  refine ⟨p.coeff,fun i _ => hp.2 i,?_⟩
  intro t x
  rw [h]
  cases x with
  | none => rfl
  | some x =>
    rw [ev,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp.1)]
    simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,atLine,specialize]


theorem coeff_covariance {F : ℕ → ℝ[X]} {a : ℝ}
    (hF : ∀ t z, f t z = atLine d (specialize F t) z)
    (h : ∀ t : ℝ, t ≠ 0 → ∀ x : ℝ,
      f (-t⁻¹) (some x) = (a*(t⁻¹)^(2*d)) * f t (some ((-(t⁻¹)^2)*x))) :
    covariance d a F := by
  intro t ht k hk
  let u := a*(t⁻¹)^(2*d)
  let c := -(t⁻¹)^2
  let L := specialize F (-t⁻¹)
  let R' := specialize F t
  let A := fun i => u * c^i * R' i
  have he : slice d L = slice d A := by
    apply Polynomial.funext
    intro x
    rw [eval_slice,eval_slice]
    have hs : atLine d L (some x) = u * atLine d R' (some (c*x)) := by
      simpa only [hF] using h t ht x
    rw [hs,atLine,atLine,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [A]
    rw [mul_pow]
    ring
  have he' := congrArg (fun p : ℝ[X] => p.coeff k) he
  simpa only [coeff_slice,if_pos hk] using he'

def pencil {α : Type} [Add α] [SMul ℝ α] (A B : ℝ → α) (t : ℝ) : Line → α
  | some x => A t + x • B t
  | none => B t

open Polynomial in
theorem R.linear {A B : ℝ → ℝ} (ha : Polar.Poly.R 2 A) (hb : Polar.Poly.R 4 B) :
    R 1 (pencil A B) := by
  obtain ⟨p,hp,hpa⟩ := ha
  obtain ⟨q,hq,hqb⟩ := hb
  refine ⟨C p + C q * X^1,⟨?_,?_⟩,?_⟩
  · apply le_trans (natDegree_add_le _ _)
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  · intro i
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C]
    split_ifs <;> simp <;> omega
  · intro t x
    cases x with
    | none => rw [pencil,ev,coeff_add,coeff_C_mul_X_pow,coeff_C]; simpa using hqb t
    | some x =>
      simp only [pencil,ev,hpa,hqb,pow_one,eval_add,eval_mul,eval_C,eval_X,smul_eq_mul]
      ring

theorem M.linear {A B : ℝ → M4} (ha : Polar.Poly.M 2 A) (hb : Polar.Poly.M 4 B) :
    M 1 (pencil A B) := by
  intro i j
  have h₁ := R.linear (ha i j).1 (hb i j).1
  have h₂ := R.linear (ha i j).2 (hb i j).2
  constructor
  · convert h₁ using 1
    funext t z
    cases z <;> simp [pencil]
  · convert h₂ using 1
    funext t z
    cases z <;> simp [pencil]

end SU8.Graded
