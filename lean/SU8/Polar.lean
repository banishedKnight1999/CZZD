import SU8.CSD
import SU8.Balance
import SU8.Projection

/-!
# From a balanced block factorization to the physical radical
The arguments in this module apply to the actual compressed matrix, including
an arbitrary common positive scale. The two-branch marker is evaluated by
addition and multiplication in pairs, without choosing a square root.
-/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global
open scoped ComplexConjugate
noncomputable section
namespace SU8.Polar

def D (K : M4) := Kᴴ * K
def s (K : M4) := (D K).trace.re / 2
def q (K : M4) := (s K)^2 / 2 - ((D K)^2).trace.re / 4
def L (K : M4) (r : ℝ) := K * (((s K + r : ℝ) : ℂ) • (1 : M4) - D K)
def den (K : M4) := Real.sqrt (q K) * Real.sqrt (s K + 2 * Real.sqrt (q K))
def polar (K : M4) := (den K : ℂ)⁻¹ • L K (Real.sqrt (q K))

def T (x y : ℝ) : M4 := diagonal ![(x : ℂ), y, y, x]

theorem T_adj (x y : ℝ) : (T x y)ᴴ = T x y := by
  unfold T
  rw [diagonal_conjTranspose]
  apply congrArg (fun f : Fin 4 → ℂ => diagonal f)
  funext i
  fin_cases i <;> simp [Pi.star_apply, Complex.star_def]

theorem T_mul (x y z w : ℝ) : T x y * T z w = T (x*z) (y*w) := by
  unfold T
  rw [diagonal_mul_diagonal]
  apply congrArg (fun f : Fin 4 → ℂ => diagonal f)
  funext i
  fin_cases i <;> simp

theorem T_smul (r x y : ℝ) : (r : ℂ) • T x y = T (r*x) (r*y) := by
  unfold T
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> simp
  · simp [diagonal_apply_ne _ h]

theorem T_same (x : ℝ) : T x x = (x : ℂ) • (1 : M4) := by
  unfold T
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> simp
  · simp [diagonal_apply_ne _ h, Matrix.one_apply, h]

theorem T_sub (x y z w : ℝ) : T x y - T z w = T (x-z) (y-w) := by
  unfold T
  rw [diagonal_sub]
  apply congrArg (fun f : Fin 4 → ℂ => diagonal f)
  funext i
  fin_cases i <;> simp

theorem T_det (x y : ℝ) : (T x y).det = ((x*y : ℝ) : ℂ)^2 := by
  simp [T, Matrix.det_diagonal, Fin.prod_univ_succ]
  ring

theorem T_trace (x y : ℝ) : (T x y).trace.re = x+x+y+y := by
  simp [T, Matrix.trace_diagonal, Fin.sum_univ_succ]
  ring

theorem sand_mul (B A : M4) (ha : Un A) (X Y : M4) :
    (B * X * Aᴴ) * (A * Y * Bᴴ) = B * (X * Y) * Bᴴ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (B*X) Aᴴ A,
    show Aᴴ*A = 1 from ha, Matrix.mul_one, Matrix.mul_assoc B X Y]

theorem spectrum {K A B : M4} (hb : Un B) {x y : ℝ}
    (h : K = B * T x y * Aᴴ) : D K = A * T (x^2) (y^2) * Aᴴ := by
  rw [D,h,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,T_adj,
    ← Matrix.mul_assoc A,sand_mul _ _ hb,T_mul,← sq,← sq]

theorem trace_data {K A : M4} (ha : Un A) {m n : ℝ}
    (hd : D K = A * T m n * Aᴴ) : s K = m+n ∧ q K = m*n := by
  unfold q s
  rw [hd,sq (A * _ * _),sand_mul A A ha,T_mul,← sq m,← sq n,
    trace_mul_cycle A (T m n),trace_mul_cycle A (T (m^2) (n^2)),
    show Aᴴ*A = 1 from ha,Matrix.one_mul,Matrix.one_mul,T_trace,T_trace]
  exact SU8.Balance.pairedTraceData m n

theorem scalar_minus {K A : M4} (ha : Un A) {m n : ℝ}
    (hd : D K = A * T m n * Aᴴ) (t : ℝ) :
    (t : ℂ) • (1 : M4) - D K = A * T (t-m) (t-n) * Aᴴ := by
  rw [← T_sub t t m n,T_same,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ha.right,hd]


/-- The two identities (B.2) on the actual Hermitian sector. -/
theorem quadratic {K A : M4} (ha : Un A) {m n : ℝ}
    (hd : D K = A * T m n * Aᴴ) :
    D K ^ 2 - (s K : ℂ) • D K + (q K : ℂ) • (1 : M4) = 0 ∧
    ∀ t : ℝ, ((t : ℂ) • (1 : M4) - D K).det =
      (((t^2 - s K * t + q K : ℝ) : ℂ))^2 := by
  obtain ⟨hs,hq⟩ := trace_data ha hd
  constructor
  · have hz : D K * ((s K : ℂ) • (1 : M4) - D K) = (q K : ℂ) • (1 : M4) := by
      rw [scalar_minus ha hd,hd,sand_mul A A ha,T_mul,hs,hq,
        add_sub_cancel_left, add_sub_cancel_right, mul_comm n m,T_same,
        Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ha.right]
    rw [← hz, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sq]
    exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)
  · intro t
    have he : A.det * Aᴴ.det = 1 := by rw [← det_mul,ha.right,det_one]
    rw [scalar_minus ha hd,det_mul,det_mul,T_det,mul_right_comm,he,one_mul,
      hs,hq,show (t-m)*(t-n)=t^2-(m+n)*t+m*n by ring]

theorem radicals {K : M4} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : s K = x^2+y^2) (hq : q K = x^2*y^2) :
    Real.sqrt (q K) = x*y ∧ den K = x*y*(x+y) := by
  have hr : Real.sqrt (q K) = x*y := by
    rw [hq,← mul_pow, Real.sqrt_sq (mul_nonneg hx hy)]
  refine ⟨hr,?_⟩
  rw [den, hr, hs, show x^2+y^2+2*(x*y) = (x+y)^2 by ring, Real.sqrt_sq (add_nonneg hx hy)]

/-- Before division the polar identity holds even at a singular endpoint. -/
theorem numerator {K A B : M4} (ha : Un A) (hb : Un B) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : K = B * T x y * Aᴴ) :
    L K (Real.sqrt (q K)) = (den K : ℂ) • (B * Aᴴ) := by
  have hd := spectrum hb h
  obtain ⟨hs,hq⟩ := trace_data ha hd
  obtain ⟨hr,hden⟩ := radicals hx hy hs hq
  have hmul (X Y : M4) : (B * X * Aᴴ) * (A * Y * Aᴴ) = B * (X * Y) * Aᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (B*X) Aᴴ A,
      show Aᴴ*A = 1 from ha, Matrix.mul_one, Matrix.mul_assoc B X Y]
  rw [L, scalar_minus ha hd,hs,hr,hden,h,hmul,T_mul,
    show x * (x^2 + y^2 + x*y - x^2) = x*y*(x+y) by ring,
    show y * (x^2 + y^2 + x*y - y^2) = x*y*(x+y) by ring,T_same,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

theorem explicit_polar {K A B : M4} (ha : Un A) (hb : Un B) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : K = B * T x y * Aᴴ) (hp : 0 < q K) :
    0 < den K ∧ polar K = B * Aᴴ := by
  obtain ⟨hs,_⟩ := trace_data ha (spectrum hb h)
  have hd : 0 < den K := by
    unfold den
    rw [hs]
    exact mul_pos (Real.sqrt_pos_of_pos hp) (Real.sqrt_pos_of_pos
      (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hp))))
  refine ⟨hd,?_⟩
  rw [polar,numerator ha hb hx hy h,inv_smul_smul₀ (show (den K : ℂ) ≠ 0 by exact_mod_cast hd.ne')]


def C (u : Angles) : M4 := diagonal (fun i => (Real.cos (Ang u i) : ℂ))
def S (u : Angles) : M4 := diagonal (fun i => (Real.sin (Ang u i) : ℂ))

theorem balance_iff (u : Angles) {H A : M4} (ha : Un A)
    (hh : H = A * (C u * C u - S u * S u) * Aᴴ) :
    (u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2) ↔
    H.trace = 0 ∧ (H^3).trace = 0 := by
  apply SU8.Balance.balanceMatrixIff u.h0 u.h1 u.h2 u.h3 u.h4 H A Aᴴ ha
  rw [hh]
  have he : C u * C u - S u * S u =
      diagonal ![(Real.cos (2*u.a):ℂ),Real.cos (2*u.b),Real.cos (2*u.c),Real.cos (2*u.d)] := by
    simp only [C,S,diagonal_mul_diagonal,diagonal_sub]
    apply congrArg (fun f : Fin 4 → ℂ => diagonal f)
    funext i
    fin_cases i <;> simp [Ang,Real.cos_two_mul',pow_two]
  rw [he]

theorem sines (u : Angles) (had : u.a + u.d = Real.pi/2)
    (hbc : u.b + u.c = Real.pi/2) :
    S u * C u + C u * S u = T (Real.sin (2*u.a)) (Real.sin (2*u.b)) := by
  have he : S u * C u + C u * S u =
      diagonal (fun i => (Real.sin (2*Ang u i) : ℂ)) := by
    simp only [C,S,diagonal_mul_diagonal,diagonal_add]
    apply congrArg (fun f : Fin 4 → ℂ => diagonal f)
    funext i
    rw [Real.sin_two_mul]
    push_cast
    ring
  have hd : Real.sin (2*u.d) = Real.sin (2*u.a) := by
    rw [show 2*u.d = Real.pi - 2*u.a by linarith, Real.sin_pi_sub]
  have hc : Real.sin (2*u.c) = Real.sin (2*u.b) := by
    rw [show 2*u.c = Real.pi - 2*u.b by linarith, Real.sin_pi_sub]
  rw [he,T]
  apply congrArg (fun f : Fin 4 → ℂ => diagonal f)
  funext i
  fin_cases i <;> simp [Ang,hc,hd,-Complex.ofReal_sin]

/-- This statement includes arbitrary positive rescaling of the blocks, as
required for unnormalized projective axes in (3.2). -/
theorem scaled_csd (u : Angles) {U : M8} {A B P Q H K J : M4}
    (hp : Un P) (hq : Un Q)
    (hf : U = diag2 A B * core (C u) (S u) * diag2 P Q)
    (ho : obs U = fromBlocks H Kᴴ K J)
    (had : u.a + u.d = Real.pi/2) (hbc : u.b + u.c = Real.pi/2)
    {c : ℝ} (hc : 0 < c) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ (c : ℂ) • K = B * T x y * Aᴴ := by
  have hcs : CS (C u) (S u) := SU8.CSD.reference_cs u
  rw [hf, obs_right_diag _ hp hq, hcs.obs_left, fromBlocks_inj] at ho
  refine ⟨c*Real.sin (2*u.a), c*Real.sin (2*u.b), ?_, ?_, ?_⟩
  · exact mul_nonneg hc.le (Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [u.h0],by linarith [u.h1,u.h2,u.h3,u.h4]⟩)
  · exact mul_nonneg hc.le (Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [u.h0,u.h1],by linarith [u.h2,u.h3,u.h4]⟩)
  · rw [← ho.2.2.1,sines u had hbc,← T_smul,Matrix.mul_smul,Matrix.smul_mul]

/-- From trace constraints on the actual blocks to the paired spectrum, for
*each* relative unitary, without assuming invertibility of K. -/
theorem paired_blocks {U : M8} {H K J R : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (ht : H.trace = 0) (hb3 : (H^3).trace = 0)
    (hr : Rel H K J R) {c : ℝ} (hc : 0 < c) :
    ∃ (A B : M4) (x y : ℝ), Un A ∧ Un B ∧ R = B*Aᴴ ∧
      0 ≤ x ∧ 0 ≤ y ∧ (c : ℂ) • K = B * T x y * Aᴴ := by
  obtain ⟨u,A,B,P,Q,ha,hb,hp,hq,hf⟩ := SU8.CSD.exists_csd U hu
  change U = diag2 A B * core (C u) (S u) * diag2 P Q at hf
  have hcs : CS (C u) (S u) := SU8.CSD.reference_cs u
  have he := ho
  rw [hf, obs_right_diag _ hp hq, hcs.obs_left, fromBlocks_inj] at he
  obtain ⟨had,hbc⟩ := (balance_iff u ha he.1.symm).mpr ⟨ht,hb3⟩
  obtain ⟨B',P',Q',hb',hp',hq',hf',hr'⟩ :=
    (relative_fiber_iff hcs ha hb hp hq hf ho).mp hr
  obtain ⟨x,y,hx,hy,hk⟩ := scaled_csd u hp' hq' hf' ho had hbc hc
  exact ⟨A,B',x,y,ha,hb',hr',hx,hy,hk⟩

theorem has_relative {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) : ∃ R, Rel H K J R := by
  obtain ⟨u,A,B,P,Q,ha,hb,hp,hq,hf⟩ := SU8.CSD.exists_csd U hu
  exact ⟨_,from_csd (SU8.CSD.reference_cs u) ha hb hp hq hf ho⟩

/-- Full uniqueness and recovery in (3.4) for nonsingular balanced blocks. -/
theorem polar_iff {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (ht : H.trace = 0) (hb3 : (H^3).trace = 0)
    {c : ℝ} (hc : 0 < c) (hp : 0 < q ((c : ℂ) • K)) :
    0 < den ((c : ℂ) • K) ∧ ∀ R, Rel H K J R ↔ R = polar ((c : ℂ) • K) := by
  have h (R : M4) (hr : Rel H K J R) :
      0 < den ((c : ℂ) • K) ∧ polar ((c : ℂ) • K) = R := by
    obtain ⟨A,B,x,y,ha,hb,hR,hx,hy,hk⟩ := paired_blocks hu ho ht hb3 hr hc
    rw [hR]
    exact explicit_polar ha hb hx hy hk hp
  obtain ⟨R,hr⟩ := has_relative hu ho
  exact ⟨(h R hr).1,fun V => ⟨fun hv => (h V hv).2.symm, fun hv =>
    (show V = R from hv.trans (h R hr).2).symm ▸ hr⟩⟩


theorem regular_iff {K A B : M4} (ha : Un A) (hb : Un B) {x y : ℝ}
    (h : K = B * T x y * Aᴴ) : 0 < q K ↔ K.det ≠ 0 := by
  have hA : Aᴴ.det ≠ 0 := by
    have hh : Aᴴ.det*A.det = 1 := by rw [← det_mul,show Aᴴ * A = 1 from ha,det_one]
    exact left_ne_zero_of_mul_eq_one hh
  have hB : B.det ≠ 0 := by
    have hh : B.det*Bᴴ.det = 1 := by rw [← det_mul,hb.right,det_one]
    exact left_ne_zero_of_mul_eq_one hh
  rw [(trace_data ha (spectrum hb h)).2,← mul_pow,h,det_mul,det_mul,T_det]
  simp at hA
  simp [sq_pos_iff, hA, hB]

/-- Nonsingularity, the repeated quadratic determinant and the matrix
annihilator for an arbitrary balanced compression. -/
theorem block_quadratic {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (ht : H.trace = 0) (hb3 : (H^3).trace = 0)
    {c : ℝ} (hc : 0 < c) :
    let V := (c : ℂ) • K
    (0 < q V ↔ K.det ≠ 0) ∧
    D V ^ 2 - (s V : ℂ) • D V + (q V : ℂ) • (1 : M4) = 0 ∧
    ∀ t : ℝ, ((t : ℂ) • (1 : M4) - D V).det =
      (((t^2 - s V * t + q V : ℝ) : ℂ))^2 := by
  obtain ⟨R,hr⟩ := has_relative hu ho
  obtain ⟨A,B,x,y,ha,hb,_,_,_,hk⟩ := paired_blocks hu ho ht hb3 hr hc
  refine ⟨?_,quadratic ha (spectrum hb hk)⟩
  change 0 < q ((c : ℂ) • K) ↔ _
  rw [regular_iff ha hb hk,det_smul]
  simp [hc.ne']

/-! Pair arithmetic for the quadratic extension. The pairs are coefficients,
not a choice of two real evaluations. No division by the radical occurs. -/
namespace Pair
variable {n : ℕ}

abbrev CM (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def ev (X : CM n × CM n) (r : ℝ) := X.1 + (r : ℂ) • X.2

def mul (a : ℝ) (X Y : CM n × CM n) : CM n × CM n :=
  (X.1*Y.1 + (a : ℂ) • (X.2*Y.2), X.1*Y.2 + X.2*Y.1)

theorem ev_mul {a r : ℝ} (h : r^2 = a) (X Y : CM n × CM n) :
    ev (mul a X Y) r = ev X r * ev Y r := by
  subst a
  simp only [ev,mul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,Complex.ofReal_pow,Complex.ofReal_mul,sq,smul_smul]
  abel

def adj (X : CM n × CM n) : CM n × CM n := (X.1ᴴ,X.2ᴴ)

theorem ev_adj (X : CM n × CM n) (r : ℝ) : ev (adj X) r = (ev X r)ᴴ := by
  simp [ev, adj, Matrix.conjTranspose_smul, Complex.star_def]

def bil (E : Triple) (X Y : M4) : M3 :=
  fun i j => (1/4 : ℂ) * trace ((E j)ᴴ * Xᵀ * E i * Y)

def compress (E : Triple) (a : ℝ) (X : M4 × M4) : M3 × M3 :=
  (bil E X.1 X.1 + (a : ℂ) • bil E X.2 X.2, bil E X.1 X.2 + bil E X.2 X.1)

theorem ev_compress (E : Triple) {a r : ℝ} (h : r^2 = a) (X : M4 × M4) :
    ev (compress E a X) r = N E (ev X r) := by
  subst a
  ext i j
  simp only [ev,compress,bil,N,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    transpose_add,transpose_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,trace_add,trace_smul,Complex.ofReal_pow]
  ring

def value (x : ℝ × ℝ) (r : ℝ) := x.1 + r*x.2

def entry (X : M3 × M3) (i j : Fin 3) : ℝ × ℝ := ((X.1 i j).re, (X.2 i j).re)

theorem value_entry (X : M3 × M3) (r : ℝ) (i j : Fin 3) :
    value (entry X i j) r = ((ev X r) i j).re := by simp [entry,value,ev]

def gram (a : ℝ) (X : M3 × M3) : Matrix (Fin 3) (Fin 3) (ℝ × ℝ) :=
  entry (mul a X (adj X) - mul a (adj X) X)

theorem ev_gram {a r : ℝ} (h : r^2 = a) (X : M3 × M3) (i j : Fin 3) :
    value (gram a X i j) r = gramDiff (ev X r) i j := by
  have sub (Y Z : M3 × M3) : ev (Y - Z) r = ev Y r - ev Z r := by
    simp only [ev,Prod.fst_sub,Prod.snd_sub,smul_sub]
    abel
  rw [gram, value_entry, sub, ev_mul h, ev_mul h, ev_adj]
  rfl

def times (a : ℝ) (x y : ℝ × ℝ) : ℝ × ℝ :=
  (x.1*y.1 + a*x.2*y.2, x.1*y.2 + x.2*y.1)

theorem value_times {a r : ℝ} (h : r^2 = a) (x y : ℝ × ℝ) :
    value (times a x y) r = value x r * value y r := by
  subst a
  simp only [times,value]
  ring

theorem value_add (x y : ℝ × ℝ) (r : ℝ) :
    value (x + y) r = value x r + value y r := by simp [value]; ring

theorem value_sub (x y : ℝ × ℝ) (r : ℝ) :
    value (x - y) r = value x r - value y r := by simp [value]; ring

def determinant (a : ℝ) (M : Matrix (Fin 3) (Fin 3) (ℝ × ℝ)) : ℝ × ℝ :=
  let term := fun i j k => times a (times a (M 0 i) (M 1 j)) (M 2 k)
  term 0 1 2 - term 0 2 1 - term 1 0 2 + term 1 2 0 + term 2 0 1 - term 2 1 0

theorem value_det {a r : ℝ} (h : r^2 = a) (X : M3 × M3) :
    value (determinant a (gram a X)) r = det (gramDiff (ev X r)) := by
  simp only [determinant, value_sub, value_add, value_times h, ev_gram h,
    Matrix.det_fin_three]

end Pair


def reduced (E : Triple) (K : M4) : ℝ × ℝ :=
  Pair.determinant (q K) (Pair.gram (q K) (Pair.compress E (q K) (L K 0,K)))

def P₀ (E : Triple) (K : M4) := (reduced E K).1
def P₁ (E : Triple) (K : M4) := (reduced E K).2
def squared (E : Triple) (K : M4) := (P₀ E K)^2 - q K * (P₁ E K)^2

/-- An exact computation of the two coefficients of the determinant modulo
the radical relation. This holds for either sign, including r = 0. -/
theorem reduction (E : Triple) (K : M4) {r : ℝ} (h : r^2 = q K) :
    P₀ E K + r * P₁ E K = F E (L K r) := by
  have he : Pair.ev (L K 0,K) r = L K r := by
    simp only [Pair.ev, L, add_zero, Complex.ofReal_add, add_smul, Matrix.mul_sub,
      Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one]
    abel
  change Pair.value (reduced E K) r = _
  rw [reduced,Pair.value_det h,Pair.ev_compress E h,he,F]

theorem branch_product (E : Triple) (K : M4) {r : ℝ} (h : r^2 = q K) :
    squared E K = F E (L K r) * F E (L K (-r)) := by
  rw [← reduction E K h, ← reduction E K (show (-r)^2 = q K by rw [neg_sq,h]), squared,← h]
  ring

theorem positive_test (E : Triple) (K : M4) (hp : 0 < q K) (hd : 0 < den K) :
    F E (polar K) = 0 ↔ squared E K = 0 ∧ P₀ E K * P₁ E K ≤ 0 := by
  have hn : ‖(den K : ℂ)⁻¹‖^12 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr (inv_ne_zero (by exact_mod_cast hd.ne')))
  rw [polar,F_homogeneous,mul_eq_zero,or_iff_right hn,← reduction E K (Real.sq_sqrt hp.le)]
  exact SU8.Balance.positiveBranchIff hp _ _

/-- Physical filtering (3.5), simultaneously in both directions. An input
solving the unsquared conditions gives the relative matrix, and conversely.
The common scale is free. -/
theorem physical_test (E : Triple) {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (ht : H.trace = 0)
    {c : ℝ} (hc : 0 < c) (hk : K.det ≠ 0) :
    let V := (c : ℂ) • K
    ((H^3).trace = 0 ∧ ∃ R, Rel H K J R ∧ F E R = 0) ↔
    ((H^3).trace = 0 ∧ squared E V = 0 ∧ P₀ E V * P₁ E V ≤ 0 ∧ 0 < q V) := by
  dsimp only
  refine and_congr_right fun hb3 => ?_
  have hp := (block_quadratic hu ho ht hb3 hc).1.mpr hk
  obtain ⟨hd,hr⟩ := polar_iff hu ho ht hb3 hc hp
  simp only [hr, exists_eq_left, positive_test E _ hp hd,and_iff_left hp]

/-- Recover the original matrix factorization for the physical root, with the
specified pair of outer factors and complementary angles. -/
theorem recover (E : Triple) {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (ht : H.trace = 0) (hb3 : (H^3).trace = 0)
    {c : ℝ} (hc : 0 < c) (hp : 0 < q ((c : ℂ) • K))
    (hz : squared E ((c : ℂ) • K) = 0)
    (hs : P₀ E ((c : ℂ) • K) * P₁ E ((c : ℂ) • K) ≤ 0) :
    ∃ (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = diag2 A B * core (C u) (S u) * diag2 P Q ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧
      B * Aᴴ = polar ((c : ℂ) • K) ∧ F E (B * Aᴴ) = 0 := by
  obtain ⟨u,A,B,P,Q,ha,hb,hP,hQ,hf⟩ := SU8.CSD.exists_csd U hu
  change U = diag2 A B * core (C u) (S u) * diag2 P Q at hf
  have hcs : CS (C u) (S u) := SU8.CSD.reference_cs u
  have he := ho
  rw [hf, obs_right_diag _ hP hQ, hcs.obs_left, fromBlocks_inj] at he
  obtain ⟨had,hbc⟩ := (balance_iff u ha he.1.symm).mpr ⟨ht,hb3⟩
  obtain ⟨hd,hr⟩ := polar_iff hu ho ht hb3 hc hp
  have hR := (hr _).mp (from_csd hcs ha hb hP hQ hf ho)
  refine ⟨u,A,B,P,Q,ha,hb,hP,hQ,hf,had,hbc,hR,?_⟩
  rw [hR]
  exact (positive_test E _ hp hd).mpr ⟨hz,hs⟩


/-! The actual determinant computation has polynomial coefficients along
any affine input line, including all degenerate directions. -/
namespace Poly
open scoped Polynomial
open Pair

def R (d : ℕ) (f : ℝ → ℝ) := ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ x, f x = p.eval x
def Zc (d : ℕ) (f : ℝ → ℂ) := R d (fun x => (f x).re) ∧ R d (fun x => (f x).im)
def M {n : ℕ} (d : ℕ) (A : ℝ → CM n) := ∀ i j, Zc d (fun x => A x i j)
def MP {n : ℕ} (d e : ℕ) (A : ℝ → CM n × CM n) :=
  M d (fun x => (A x).1) ∧ M e (fun x => (A x).2)
def RP (d e : ℕ) (f : ℝ → ℝ × ℝ) := R d (fun x => (f x).1) ∧ R e (fun x => (f x).2)

variable {d e a b : ℕ}
theorem R.const (a : ℝ) : R d (fun _ => a) :=
  ⟨Polynomial.C a,by simp,fun _ => Polynomial.eval_C.symm⟩
theorem R.id : R 1 (fun x => x) := ⟨Polynomial.X,by simp,fun _ => Polynomial.eval_X.symm⟩
variable {f g : ℝ → ℝ}
theorem R.add (hf : R d f) (hg : R d g) : R d (fun x => f x + g x) := by
  obtain ⟨p,hpd,hp⟩ := hf
  obtain ⟨q,hqd,hq⟩ := hg
  exact ⟨p+q,by simpa using Polynomial.natDegree_add_le_of_le hpd hqd,fun x => by simp only [hp,hq,Polynomial.eval_add]⟩
theorem R.sub (hf : R d f) (hg : R d g) : R d (fun x => f x - g x) := by
  obtain ⟨p,hpd,hp⟩ := hf
  obtain ⟨q,hqd,hq⟩ := hg
  exact ⟨p-q,by simpa using Polynomial.natDegree_sub_le_of_le hpd hqd,fun x => by simp only [hp,hq,Polynomial.eval_sub]⟩
theorem R.mul (hf : R d f) (hg : R e g) : R (d+e) (fun x => f x * g x) := by
  obtain ⟨p,hpd,hp⟩ := hf
  obtain ⟨q,hqd,hq⟩ := hg
  exact ⟨p*q,Polynomial.natDegree_mul_le_of_le hpd hqd,fun x => by simp only [hp,hq,Polynomial.eval_mul]⟩
theorem R.neg (hf : R d f) : R d (fun x => - f x) := by
  simpa using (R.const 0).sub hf
theorem R.div (hf : R d f) (c : ℝ) : R d (fun x => f x / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (R.const (d := 0) c⁻¹)
theorem R.sq (hf : R d f) : R (d+d) (fun x => (f x)^2) := by
  simpa only [pow_two] using hf.mul hf
theorem R.sum {n : ℕ} {F : Fin n → ℝ → ℝ} (h : ∀ i, R d (F i)) :
    R d (fun x => ∑ i, F i x) := by
  unfold R at h
  choose p hd hp using h
  exact ⟨∑ i, p i,Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => hd i),fun x => by simp only [hp,Polynomial.eval_finset_sum]⟩

variable {z w : ℝ → ℂ}
theorem Zc.const (a : ℂ) : Zc d (fun _ => a) := ⟨R.const _,R.const _⟩
theorem Zc.real (hf : R d f) : Zc d (fun x => (f x : ℂ)) := ⟨hf,R.const 0⟩
theorem Zc.add (hz : Zc d z) (hw : Zc d w) : Zc d (fun x => z x + w x) :=
  ⟨hz.1.add hw.1,hz.2.add hw.2⟩
theorem Zc.sub (hz : Zc d z) (hw : Zc d w) : Zc d (fun x => z x - w x) :=
  ⟨hz.1.sub hw.1,hz.2.sub hw.2⟩
theorem Zc.mul (hz : Zc d z) (hw : Zc e w) : Zc (d+e) (fun x => z x * w x) :=
  ⟨(hz.1.mul hw.1).sub (hz.2.mul hw.2),(hz.1.mul hw.2).add (hz.2.mul hw.1)⟩
theorem Zc.star (hz : Zc d z) : Zc d (fun x => star (z x)) := ⟨hz.1,hz.2.neg⟩
theorem Zc.sum {n : ℕ} {F : Fin n → ℝ → ℂ} (h : ∀ i, Zc d (F i)) :
    Zc d (fun x => ∑ i, F i x) := by
  unfold Zc
  simp only [Complex.re_sum, Complex.im_sum]
  exact ⟨R.sum (F := fun i x => (F i x).re) (fun i => (h i).1),
    R.sum (F := fun i x => (F i x).im) (fun i => (h i).2)⟩

variable {n : ℕ} {A B : ℝ → CM n}
theorem M.const (a : CM n) : M d (fun _ => a) := fun _ _ => Zc.const _
theorem M.add (ha : M d A) (hb : M d B) : M d (fun x => A x + B x) :=
  fun i j => (ha i j).add (hb i j)
theorem M.sub (ha : M d A) (hb : M d B) : M d (fun x => A x - B x) :=
  fun i j => (ha i j).sub (hb i j)
theorem M.smul (ha : M d A) (hz : Zc e z) : M (e+d) (fun x => z x • A x) :=
  fun i j => hz.mul (ha i j)
theorem M.adj (ha : M d A) : M d (fun x => (A x)ᴴ) := fun i j => (ha j i).star
theorem M.tr (ha : M d A) : M d (fun x => (A x)ᵀ) := fun i j => ha j i
theorem M.mul (ha : M d A) (hb : M e B) : M (d+e) (fun x => A x * B x) := by
  intro i j
  exact Zc.sum (F := fun k x => A x i k * B x k j) (fun k => (ha i k).mul (hb k j))
theorem M.trace (ha : M d A) : Zc d (fun x => (A x).trace) :=
  Zc.sum (F := fun i x => A x i i) (fun i => ha i i)
theorem M.affine (A B : CM n) : M 1 (fun x : ℝ => A + (x : ℂ) • B) :=
  (M.const A).add ((M.const (d := 0) B).smul (Zc.real R.id))

variable {X Y : ℝ → CM n × CM n}
theorem MP.mul (hx : MP 6 4 X) (hy : MP 6 4 Y) (hf : R 4 f) :
    MP 12 10 (fun x => Pair.mul (f x) (X x) (Y x)) :=
  ⟨(hx.1.mul hy.1).add ((hx.2.mul hy.2).smul (Zc.real hf)),
    (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩
theorem MP.adj (hx : MP d e X) : MP d e (fun x => Pair.adj (X x)) := ⟨hx.1.adj,hx.2.adj⟩
theorem MP.sub (hx : MP d e X) (hy : MP d e Y) : MP d e (fun x => X x - Y x) :=
  ⟨hx.1.sub hy.1,hx.2.sub hy.2⟩
theorem M.bil (E : Triple) {A B : ℝ → M4} (ha : M d A) (hb : M e B) :
    M (d+e) (fun x => Pair.bil E (A x) (B x)) := fun i j =>
  by
    simpa only [zero_add,add_zero] using (Zc.const (d := 0) (1/4:ℂ)).mul (((((M.const (d := 0) (E j)ᴴ).mul ha.tr).mul (M.const (d := 0) (E i))).mul hb).trace)
theorem MP.compress (E : Triple) {X : ℝ → M4 × M4} (hx : MP 3 1 X) (hf : R 4 f) :
    MP 6 4 (fun x => Pair.compress E (f x) (X x)) :=
  ⟨(M.bil E hx.1 hx.1).add ((M.bil E hx.2 hx.2).smul (Zc.real hf)),
    (M.bil E hx.1 hx.2).add (M.bil (d := 1) (e := 3) E hx.2 hx.1)⟩
theorem MP.gram {X : ℝ → M3 × M3} (hx : MP 6 4 X) (hf : R 4 f) (i j : Fin 3) :
    RP 12 10 (fun x => Pair.gram (f x) (X x) i j) := by
  have h := (hx.mul hx.adj hf).sub (hx.adj.mul hx hf)
  exact ⟨(h.1 i j).1,(h.2 i j).1⟩


variable {u v : ℝ → ℝ × ℝ}
theorem RP.add (hu : RP d e u) (hv : RP d e v) : RP d e (fun x => u x + v x) :=
  ⟨hu.1.add hv.1,hu.2.add hv.2⟩
theorem RP.sub (hu : RP d e u) (hv : RP d e v) : RP d e (fun x => u x - v x) :=
  ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩
theorem R.mixed (hf : R d f) (hg : R e g) : R (max d e) (fun x => f x + g x) := by
  obtain ⟨p,hpd,hp⟩ := hf
  obtain ⟨q,hqd,hq⟩ := hg
  exact ⟨p+q,Polynomial.natDegree_add_le_of_le hpd hqd,fun x => by simp only [hp,hq,Polynomial.eval_add]⟩
theorem RP.times (hu : RP d e u) (hv : RP a b v) (hf : R 4 f) :
    RP (max (d+a) (4+e+b)) (max (d+b) (e+a)) (fun x => Pair.times (f x) (u x) (v x)) :=
  ⟨(hu.1.mul hv.1).mixed ((hf.mul hu.2).mul hv.2),(hu.1.mul hv.2).mixed (hu.2.mul hv.1)⟩
theorem MP.det {X : ℝ → M3 × M3} (hx : MP 6 4 X) (hf : R 4 f) :
    RP 36 34 (fun x => Pair.determinant (f x) (Pair.gram (f x) (X x))) := by
  have h (i j k : Fin 3) := ((hx.gram hf 0 i).times (hx.gram hf 1 j) hf).times
    (hx.gram hf 2 k) hf
  exact (((((h 0 1 2).sub (h 0 2 1)).sub (h 1 0 2)).add (h 1 2 0)).add
    (h 2 0 1)).sub (h 2 1 0)

variable {K : ℝ → M4}
theorem M.D (hk : M 1 K) : M 2 (fun x => Polar.D (K x)) := hk.adj.mul hk
theorem M.s (hk : M 1 K) : R 2 (fun x => Polar.s (K x)) := hk.D.trace.1.div 2
theorem M.q (hk : M 1 K) : R 4 (fun x => Polar.q (K x)) := by
  simp only [Polar.q, pow_two (Polar.D _)]
  exact (hk.s.sq.div 2).sub ((hk.D.mul hk.D).trace.1.div 4)
theorem M.L (hk : M 1 K) : M 3 (fun x => Polar.L (K x) 0) :=
  hk.mul (((M.const (d := 0) 1).smul (Zc.real (hk.s.add (R.const 0)))).sub hk.D)
theorem M.reduced (E : Triple) (hk : M 1 K) : RP 36 34 (fun x => Polar.reduced E (K x)) := by
  have hx : MP 3 1 (fun x => (Polar.L (K x) 0, K x)) := ⟨hk.L,hk⟩
  exact (hx.compress E hk.q).det hk.q
theorem M.squared (E : Triple) (hk : M 1 K) : R 72 (fun x => Polar.squared E (K x)) := by
  have hr := hk.reduced E
  exact hr.1.sq.sub (hk.q.mul hr.2.sq)

open SU8.Projection in
/-- Long division of an arbitrary polynomial by a monic cubic, including a
polynomial quotient witness. The monomial step is the actual shift rule. -/
theorem reduce_cubic (p : Projection.Triple ℝ) (P : ℝ[X]) :
    ∃ (r : Projection.Triple ℝ) (h : ℝ[X]), ∀ x, P.eval x =
      quad r x + cubic p x * h.eval x := by
  induction P using Polynomial.induction_on with
  | C a =>
    refine ⟨⟨a,0,0⟩,0,fun x => ?_⟩
    simp [quad]
  | add P Q ih jh =>
    obtain ⟨r,h,he⟩ := ih
    obtain ⟨t,k,ke⟩ := jh
    refine ⟨⟨r.a+t.a,r.b+t.b,r.c+t.c⟩,h+k,fun x => ?_⟩
    rw [Polynomial.eval_add,he,ke,Polynomial.eval_add]
    simp only [quad]
    ring
  | monomial n a ih =>
    obtain ⟨r,h,he⟩ := ih
    refine ⟨shift p r,Polynomial.X*h + Polynomial.C r.c,fun x => ?_⟩
    rw [pow_succ,← mul_assoc,Polynomial.eval_mul,he,shift_eval]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    ring

/-- The remainder hypothesis of the multiplication-matrix method follows
from polynomiality of K. This includes every affine pencil A + x B. -/
theorem remainder (E : Triple) (p : Projection.Triple ℝ) (hk : M 1 K) :
    ∃ r, Projection.Reduction p r (P₀ E ∘ K) (P₁ E ∘ K) (Polar.q ∘ K) := by
  obtain ⟨P,_,hP⟩ := hk.squared E
  obtain ⟨r,h,he⟩ := reduce_cubic p P
  exact ⟨r,fun x => h.eval x,fun x => (hP x).trans (he x)⟩

end Poly

namespace Input
open SU8.Projection
theorem det_zero {p r : Projection.Triple ℝ} {x : ℝ}
    (hc : cubic p x = 0) (hr : quad r x = 0) : (mult p r).det = 0 := by
  have h₁ : quad (shift p r) x = 0 := by rw [shift_eval,hc,hr];ring
  have h₂ : quad (shift p (shift p r)) x = 0 := by rw [shift_eval,hc,h₁];ring
  have aux (u v w : Projection.Triple ℝ)
      (hu : quad u x = 0) (hv : quad v x = 0) (hw : quad w x = 0) :
      (cols u v w).det = 0 := by
    rw [← cofactor_det]
    simp only [dot,cof]
    unfold quad at hu hv hw
    linear_combination (v.b*w.c-v.c*w.b)*hu + (u.c*w.b-u.b*w.c)*hv + (u.b*v.c-u.c*v.b)*hw
  exact aux r _ _ hr h₁ h₂


def pencil (A B : M4) (x : ℝ) := A + (x : ℂ) • B

def leading (B : M4) := (B^3).trace.re

/-- Monic normalization of the actual cubic along the input line. -/
def coeff (A B : M4) : Projection.Triple ℝ :=
  ⟨leading A / leading B,
   ((A*A*B).trace.re + (A*B*A).trace.re + (B*A*A).trace.re) / leading B,
   ((B*B*A).trace.re + (B*A*B).trace.re + (A*B*B).trace.re) / leading B⟩

theorem cubic_identity (A B : M4) (hb : leading B ≠ 0) (x : ℝ) :
    ((pencil A B x)^3).trace.re = leading B * cubic (coeff A B) x := by
  unfold cubic coeff
  simp only [mul_add, ← mul_assoc]
  have h₁ (a : ℝ) : leading B * (a / leading B) = a := mul_div_cancel₀ _ hb
  have h₂ (a b : ℝ) : leading B * a * (b / leading B) = a * b := by
    rw [mul_comm (leading B) a,mul_assoc,h₁]
  simp only [h₂,h₁]
  simp only [pencil,leading,pow_succ,pow_zero,Matrix.one_mul, Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,trace_smul,trace_add,Complex.add_re,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem cubic_chart (A B : M4) (h : leading A ≠ 0 ∨ leading B ≠ 0) :
    (∀ x, leading (pencil A B x) = 0 ↔ cubic (coeff A B) x = 0) ∨
    (∀ x, leading (pencil B A x) = 0 ↔ cubic (coeff B A) x = 0) := by
  rcases h with ha|hb
  · right
    intro x
    rw [leading,cubic_identity _ _ ha,mul_eq_zero,or_iff_right ha]
  · left
    intro x
    rw [leading,cubic_identity _ _ hb,mul_eq_zero,or_iff_right hb]

/-- True projection on every input slice. The three polynomials are the
trace cubic, the radical norm and the multiplication determinant. -/
theorem project (E : Marker.Triple) (A B X Y : M4) (hb : leading B ≠ 0) :
    let p := coeff A B
    let K := pencil X Y
    ∃ r, Reduction p r (P₀ E ∘ K) (P₁ E ∘ K) (q ∘ K) ∧
      (∀ x, leading (pencil A B x) = 0 → squared E (K x) = 0 → (mult p r).det = 0) ∧
      ((mult p r).adjugate 2 0 ≠ 0 → (mult p r).det = 0 →
        ∀ x, (leading (pencil A B x) = 0 ∧ squared E (K x) = 0) ↔ x = lift p r) := by
  let p := coeff A B
  let K := pencil X Y
  have hc (x : ℝ) : leading (pencil A B x) = 0 ↔ cubic p x = 0 := by
    rw [leading,cubic_identity _ _ hb,mul_eq_zero,or_iff_right hb]
  obtain ⟨r,hr⟩ := Poly.remainder E p (K := K) (Poly.M.affine X Y)
  refine ⟨r,hr,?_,?_⟩
  · intro x h hx
    have he := (hc x).mp h
    apply det_zero he
    obtain ⟨f,hf⟩ := hr
    have hi : squared E (K x) = quad r x + cubic p x * f x := hf x
    rwa [hi,he,zero_mul,add_zero] at hx
  · intro ha hd x
    rw [hc]
    exact unique_squared_solution ha hd hr x

theorem signed_criterion (E : Marker.Triple) {p r : Projection.Triple ℝ}
    {K : ℝ → M4} (hr : Reduction p r (P₀ E ∘ K) (P₁ E ∘ K) (q ∘ K))
    (ha : (mult p r).adjugate 2 0 ≠ 0) (hd : (mult p r).det = 0)
    (hn : P₁ E (K (lift p r)) ≠ 0) (x : ℝ) :
    (cubic p x = 0 ∧ squared E (K x) = 0 ∧
       P₀ E (K x)*P₁ E (K x) ≤ 0 ∧ 0 < q (K x)) ↔
    (x = lift p r ∧ 0 < -P₀ E (K (lift p r)) / P₁ E (K (lift p r))) := by
  constructor
  · rintro ⟨hc,hz,hs,hq⟩
    have he := (unique_squared_solution ha hd hr x).mp ⟨hc,hz⟩
    have hf := (Balance.positiveBranchIff hq _ _).mpr ⟨hz,hs⟩
    exact ⟨he,(physical_iff ha hd hr hn).mp
      ⟨x,Real.sqrt (q (K x)),Real.sqrt_pos_of_pos hq,hc,Real.sq_sqrt hq.le,hf⟩⟩
  · rintro ⟨rfl,hpos⟩
    let y := lift p r
    let b := -P₀ E (K y) / P₁ E (K y)
    obtain ⟨hc,hq,he⟩ := (signed_lift ha hd hr hn y b).mpr ⟨rfl,rfl⟩
    change b^2 = q (K y) at hq
    have hp : 0 < q (K y) := hq ▸ pow_pos (show 0 < b from hpos) 2
    have hb : Real.sqrt (q (K y)) = b := by rw [← hq,Real.sqrt_sq (show 0 < b from hpos).le]
    have hs : P₀ E (K y) + Real.sqrt (q (K y))*P₁ E (K y) = 0 := by rw [hb]; exact he
    have ht := (Balance.positiveBranchIff hp _ _).mp hs
    exact ⟨hc,ht.1,ht.2,hp⟩


/-- Degree bounds along the actual affine input pencil, derived entry by entry
without an oracle for the projected coefficients. -/
theorem degrees (E : Marker.Triple) (A B X Y : M4) :
    Poly.R 3 (leading ∘ pencil A B) ∧ Poly.R 4 (q ∘ pencil X Y) ∧
    Poly.R 36 (P₀ E ∘ pencil X Y) ∧ Poly.R 34 (P₁ E ∘ pencil X Y) ∧
    Poly.R 72 (squared E ∘ pencil X Y) := by
  have hh := Poly.M.affine A B
  have hk := Poly.M.affine X Y
  have he := hk.reduced E
  refine ⟨?_,hk.q,he.1,he.2,hk.squared E⟩
  simp only [Function.comp_def,leading,pow_succ,pow_zero,Matrix.one_mul]
  exact ((hh.mul hh).mul hh).trace.1

/-- The physical root of a nonsingular slice yields a CSD of the original
unitary. The input variable is obtained by the specified adjugate formula. -/
theorem lift_recover (E : Marker.Triple) {p r : Projection.Triple ℝ} {V : ℝ → M4}
    (hr : Reduction p r (P₀ E ∘ V) (P₁ E ∘ V) (q ∘ V))
    (ha : (mult p r).adjugate 2 0 ≠ 0) (hd : (mult p r).det = 0)
    (hn : P₁ E (V (lift p r)) ≠ 0)
    (hs : 0 < -P₀ E (V (lift p r)) / P₁ E (V (lift p r)))
    {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (ht : H.trace = 0)
    {c : ℝ} (hc : 0 < c) (hk : V (lift p r) = (c : ℂ) • K)
    (hb : cubic p (lift p r) = 0 → (H^3).trace = 0) :
    ∃ (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = diag2 A B * core (C u) (S u) * diag2 P Q ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧
      B * Aᴴ = polar (V (lift p r)) ∧ F E (B * Aᴴ) = 0 := by
  have h := (signed_criterion E hr ha hd hn _).mpr ⟨rfl,hs⟩
  rw [hk] at h ⊢
  exact recover E hu ho ht (hb h.1) hc h.2.2.2 h.2.1 h.2.2.1

end Input

theorem zero_marker (E : Triple) : F E 0 = 0 := by
  have h := F_homogeneous E (0 : M4) (0 : ℂ)
  simpa using h

/-- Appendix B, the real vanishing statement before counting orders. At
q = 0 the numerator itself vanishes, and at a repeated polar eigenvalue the
negative branch vanishes. This does not assume a simple input root. -/
theorem extraneous (E : Triple) {K A B : M4} (ha : Un A) (hb : Un B) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : K = B * T x y * Aᴴ)
    (he : q K = 0 ∨ (s K)^2 - 4*q K = 0) : squared E K = 0 := by
  have hd := spectrum hb h
  obtain ⟨hs,hq⟩ := trace_data ha hd
  have hpos : 0 ≤ q K := by rw [hq]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [branch_product E K (Real.sq_sqrt hpos)]
  rcases he with hz|hz
  · rw [numerator ha hb hx hy h,den,hz,Real.sqrt_zero,zero_mul,Complex.ofReal_zero,
      zero_smul,zero_marker,zero_mul]
  · have heq : x^2 = y^2 := by
      rw [hs,hq] at hz
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      linear_combination hz
    have hr : Real.sqrt (q K) = x^2 := by
      rw [hq,← heq,← sq,Real.sqrt_sq (sq_nonneg _)]
    have ht : L K (-Real.sqrt (q K)) = 0 := by
      rw [L,scalar_minus ha hd,hs,hr,← heq,add_neg_cancel_right,sub_self,T_same,
        Complex.ofReal_zero,zero_smul,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_zero]
    rw [ht,zero_marker,mul_zero]


/-- Exact factorization on the balanced real locus. The second frame
contains the involution distinguishing the two singular subspaces.
This is a pointwise formula, not divisibility in a polynomial ring. -/
theorem balanced_product (E : Triple) {K A B : M4} (ha : Un A) (hb : Un B)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : K = B * T x y * Aᴴ) :
    squared E K = (q K)^12 * ((s K)^2 - 4*q K)^6 *
      F E (B*Aᴴ) * F E (B*T 1 (-1)*Aᴴ) := by
  have hd := spectrum hb h
  obtain ⟨hs,hq⟩ := trace_data ha hd
  obtain ⟨hr,hn⟩ := radicals hx hy hs hq
  have hpos : 0 ≤ q K := by rw [hq]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmul (X Y : M4) : (B * X * Aᴴ) * (A * Y * Aᴴ) = B * (X * Y) * Aᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (B*X) Aᴴ A,
      show Aᴴ*A = 1 from ha, Matrix.mul_one, Matrix.mul_assoc B X Y]
  have hm : L K (-Real.sqrt (q K)) =
      ((x*y*(y-x) : ℝ) : ℂ) • (B*T 1 (-1)*Aᴴ) := by
    rw [L, scalar_minus ha hd,hs,hr,h,hmul,T_mul,← Matrix.smul_mul,← Matrix.mul_smul,T_smul,
      show x * (x^2 + y^2 + -(x*y) - x^2) = x*y*(y-x)*1 by ring,
      show y * (x^2 + y^2 + -(x*y) - y^2) = x*y*(y-x)*(-1) by ring]
  have ht (t : ℝ) : ‖(t : ℂ)‖^12 = t^12 := by
    rw [Complex.norm_real,Real.norm_eq_abs,show 12 = 2*6 by decide,pow_mul,pow_mul,sq_abs]
  rw [branch_product E K (Real.sq_sqrt hpos),numerator ha hb hx hy h,hm,
    F_homogeneous,F_homogeneous,ht,ht,hn,hs,hq]
  have he : (x*y*(x+y))^12 * (x*y*(y-x))^12 =
      (x^2*y^2)^12 * ((x^2+y^2)^2 - 4*(x^2*y^2))^6 := by
    rw [← mul_pow,show x*y*(x+y)*(x*y*(y-x)) = (x^2*y^2)*(y^2-x^2) by ring,
      mul_pow,show (x^2+y^2)^2 - 4*(x^2*y^2) = (y^2-x^2)^2 by ring,← pow_mul]
  rw [← he]
  ac_rfl

/-- The reversal identity applies even off the balanced locus. -/
theorem reverse_parameters (K : M4) : s (-Kᴴ) = s K ∧ q (-Kᴴ) = q K := by
  have hd : D (-Kᴴ) = K*Kᴴ := by simp [D]
  have hs : s (-Kᴴ) = s K := by rw [s,s,hd,D,trace_mul_comm]
  refine ⟨hs,?_⟩
  rw [q,q,hs,hd,D,sq (K*_ : M4),sq (Kᴴ*_ : M4),← Matrix.mul_assoc,
    trace_mul_comm _ Kᴴ]
  simp only [Matrix.mul_assoc]

theorem reverse_L (K : M4) (r : ℝ) : L (-Kᴴ) r = -(L K r)ᴴ := by
  have hd : D (-Kᴴ) = K*Kᴴ := by simp [D]
  have hd' : (D K)ᴴ = D K := by simp [D]
  rw [L,L,(reverse_parameters K).1,hd,conjTranspose_mul,conjTranspose_sub,hd',
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,conjTranspose_one,
    neg_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,D,Matrix.mul_assoc]

namespace Pair

theorem bil_reverse (E : Triple) (X Y : M4) : bil E (-Xᴴ) (-Yᴴ) = (bil E X Y)ᴴ := by
  ext i j
  rw [conjTranspose_apply]
  unfold bil
  rw [transpose_neg, mul_neg (E j)ᴴ,neg_mul,neg_mul_neg,StarMul.star_mul,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    show (Xᵀ)ᴴ = (Xᴴ)ᵀ by rfl,show star (1/4:ℂ) = 1/4 by norm_num,
    trace_mul_comm Yᴴ,Matrix.mul_assoc (E j)ᴴ]
  exact mul_comm _ _

theorem compress_reverse (E : Triple) (a : ℝ) (X Y : M4) :
    compress E a (-Xᴴ,-Yᴴ) = adj (compress E a (X,Y)) := by
  simp [compress,adj,bil_reverse,conjTranspose_smul,Complex.star_def]

theorem gram_reverse (a : ℝ) (X : M3 × M3) : gram a (adj X) = -gram a X := by
  have hh : adj (adj X) = X := by simp [adj]
  rw [gram,gram,hh,← neg_sub]
  ext i j <;> simp [entry]

theorem times_neg (a : ℝ) (x y : ℝ × ℝ) :
    times a (-x) y = -times a x y ∧ times a x (-y) = -times a x y := by
  constructor <;> ext <;> simp [times] <;> ring

theorem determinant_neg (a : ℝ) (M : Matrix (Fin 3) (Fin 3) (ℝ × ℝ)) :
    determinant a (-M) = -determinant a M := by
  simp only [determinant, Matrix.neg_apply, fun x y => (times_neg a x y).1,
    fun x y => (times_neg a x y).2,neg_neg]
  abel

end Pair

theorem reverse_coefficients (E : Triple) (K : M4) :
    reduced E (-Kᴴ) = -reduced E K := by
  rw [reduced,reduced,(reverse_parameters K).2,reverse_L,Pair.compress_reverse,
    Pair.gram_reverse, Pair.determinant_neg]

theorem reverse_squared (E : Triple) (K : M4) : squared E (-Kᴴ) = squared E K := by
  simp [squared,P₀,P₁,reverse_coefficients,(reverse_parameters K).2]



theorem central_dets (u : Angles) (had : u.a + u.d = Real.pi/2)
    (hbc : u.b + u.c = Real.pi/2) :
    (C u).det = ((Real.sin (2*u.a)*Real.sin (2*u.b) : ℝ) : ℂ) / 4 ∧
    (S u).det = ((Real.sin (2*u.a)*Real.sin (2*u.b) : ℝ) : ℂ) / 4 := by
  have hd : u.d = Real.pi/2 - u.a := by linarith
  have hc : u.c = Real.pi/2 - u.b := by linarith
  simp [C,S,det_diagonal,Fin.prod_univ_succ,Ang,hd,hc,Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub,Real.sin_two_mul,-Complex.ofReal_cos,-Complex.ofReal_sin]
  all_goals constructor <;> ring

/-- The matrix implication in the exclusion test (4.1). At a singular
balanced compression each of the four rotated blocks is singular. -/
theorem singular_four_blocks {U : M8} {H K J : M4} (hu : Un U)
    (ho : obs U = fromBlocks H Kᴴ K J) (ht : H.trace = 0) (hb3 : (H^3).trace = 0)
    (hk : K.det = 0) :
    U.toBlocks₁₁.det = 0 ∧ U.toBlocks₁₂.det = 0 ∧
    U.toBlocks₂₁.det = 0 ∧ U.toBlocks₂₂.det = 0 := by
  obtain ⟨u,A,B,P,Q,ha,hb,hP,hQ,hf⟩ := SU8.CSD.exists_csd U hu
  change U = diag2 A B * core (C u) (S u) * diag2 P Q at hf
  have hcs : CS (C u) (S u) := SU8.CSD.reference_cs u
  rw [hf, obs_right_diag _ hP hQ, hcs.obs_left, fromBlocks_inj] at ho
  obtain ⟨had,hbc⟩ := (balance_iff u ha ho.1.symm).mpr ⟨ht,hb3⟩
  have hA : Aᴴ.det ≠ 0 := by
    have he : Aᴴ.det*A.det = 1 := by rw [← det_mul,show Aᴴ * A = 1 from ha,det_one]
    exact left_ne_zero_of_mul_eq_one he
  have hB : B.det ≠ 0 := by
    have he : B.det*Bᴴ.det = 1 := by rw [← det_mul,hb.right,det_one]
    exact left_ne_zero_of_mul_eq_one he
  rw [← ho.2.2.1,sines u had hbc,det_mul,det_mul,T_det,mul_eq_zero,or_iff_left hA,
    mul_eq_zero,or_iff_right hB] at hk
  have hz := sq_eq_zero_iff.mp hk
  obtain ⟨hC,hS⟩ := central_dets u had hbc
  rw [hz,zero_div] at hC hS
  rw [hf]
  simp [diag2,core,fromBlocks_multiply,det_mul,det_neg,hC,hS]

/-- The topological choice implies a zero of the actual squared equations.
Only for the additional recovery and sign test do we need nonsingularity. -/
theorem global_elimination {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {d : Data} (bu : SU8.Compatibility.ZeroPrinciple revX revY) (cover : FrameCover Z d)
    (E : Triple) (c : Axes → ℝ) (hc : ∀ p, 0 < c p) :
    ∃ p : Axes, let V := (c p : ℂ) • d.K p
      (d.H p).trace = 0 ∧ ((d.H p)^3).trace = 0 ∧ squared E V = 0 ∧
      ((d.K p).det ≠ 0 → P₀ E V * P₁ E V ≤ 0 ∧ 0 < q V ∧
        Rel (d.H p) (d.K p) (d.J p) (polar V) ∧ F E (polar V) = 0) := by
  obtain ⟨p,B,P,Q,hB,hP,hQ,hf,had,hbc,hF⟩ := compatible_csd bu cover E
  rw [d.cos_diag p,d.sin_diag p] at hf
  change d.U p = diag2 (d.A p) B * core (C (d.θ p)) (S (d.θ p)) * diag2 P Q at hf
  have hcs : CS (C (d.θ p)) (S (d.θ p)) := SU8.CSD.reference_cs (d.θ p)
  have ho := d.blocks p
  rw [hf,obs_right_diag _ hP hQ,hcs.obs_left,fromBlocks_inj] at ho
  obtain ⟨ht,h3⟩ := (balance_iff (d.θ p) (d.au p) ho.1.symm).mp ⟨had,hbc⟩
  obtain ⟨x,y,hx,hy,hk⟩ := scaled_csd (d.θ p) hP hQ hf (d.blocks p) had hbc (hc p)
  refine ⟨p,ht,h3,?_,?_⟩
  · rw [balanced_product E (d.au p) hB hx hy hk,hF,mul_zero,zero_mul]
  · intro hn
    have hh : Un (d.U p) := by
      rw [hf]
      exact ((diag_unitary.mpr ⟨d.au p,hB⟩).mul hcs.unitary).mul (diag_unitary.mpr ⟨hP,hQ⟩)
    have hp := (block_quadratic hh (d.blocks p) ht h3 (hc p)).1.mpr hn
    obtain ⟨hd,he⟩ := explicit_polar (d.au p) hB hx hy hk hp
    have hz := (positive_test E _ hp hd).mp (by rw [he,hF])
    refine ⟨hz.2,hp,?_,?_⟩
    · rw [he]
      exact from_csd hcs (d.au p) hB hP hQ hf (d.blocks p)
    · rw [he,hF]

end SU8.Polar

