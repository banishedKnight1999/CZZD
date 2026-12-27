import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2.2. The algebraic relative fiber of a fixed CSD

The matrix product Xᴴ X is the Gram presentation of positive semidefiniteness.
We prove uniqueness of positive square roots directly, also for singular matrices.
The spectral input is a reference CSD, not a simplicity hypothesis.
-/
open Matrix
open scoped Matrix ComplexConjugate
noncomputable section
namespace SU8.Fiber
variable {n : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ
local notation "W" => Matrix (n ⊕ n) (n ⊕ n) ℂ

/-- A positive semidefinite complex matrix presented by a Gram factor. -/
def Positive (A : M) : Prop := ∃ X : M, A = Xᴴ * X

theorem Positive.hermitian {A : M} (hA : Positive A) : Aᴴ = A := by
  obtain ⟨X,rfl⟩ := hA
  simp

theorem gram_trace (X : M) :
    (Xᴴ * X).trace.re = ∑ i : n × n, Complex.normSq (X i.2 i.1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum,
    Complex.ofReal_re, Fintype.sum_prod_type]

theorem gram_nonneg (X : M) : 0 ≤ (Xᴴ * X).trace.re := by
  rw [gram_trace]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem zero_of_gram {X : M} (h : (Xᴴ * X).trace.re = 0) : X = 0 := by
  rw [gram_trace, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at h
  ext i j
  exact Complex.normSq_eq_zero.mp (h (j,i) (Finset.mem_univ _))

/-- Positive roots are unique. In particular no nonzero eigenvalue gap or
choice of eigenvectors enters this argument. -/
theorem positive_root_unique {P Q : M} (hp : Positive P) (hq : Positive Q)
    (hs : P * P = Q * Q) : P = Q := by
  let D := P - Q
  have hd : Dᴴ = D := by rw [show D = P - Q from rfl, conjTranspose_sub,
    hp.hermitian,hq.hermitian]
  have hz : P * D + D * Q = 0 := by
    dsimp [D]
    rw [mul_sub, sub_mul, sub_add_sub_cancel, hs, sub_self]
  obtain ⟨X,hX⟩ := hp
  obtain ⟨Y,hY⟩ := hq
  have h1 : (X * D)ᴴ * (X * D) = Dᴴ * (P * D) := by
    rw [hX,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h2 : ((D * Yᴴ)ᴴ * (D * Yᴴ)).trace = (Dᴴ * (D * Q)).trace := by
    rw [hY,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
        Matrix.trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
  have ht : ((X*D)ᴴ * (X*D)).trace.re + ((D*Yᴴ)ᴴ * (D*Yᴴ)).trace.re = 0 := by
    rw [h1,h2,← Complex.add_re, ← trace_add, ← mul_add, hz, mul_zero, trace_zero,
        Complex.zero_re]
  have hxd : X * D = 0 := zero_of_gram (by linarith [gram_nonneg (X*D),gram_nonneg (D*Yᴴ)])
  have hdy : D * Yᴴ = 0 := zero_of_gram (by linarith [gram_nonneg (X*D),gram_nonneg (D*Yᴴ)])
  have hpd : P * D = 0 := by rw [hX,Matrix.mul_assoc,hxd,mul_zero]
  have hqd : Q * D = 0 := by
    have ht' := congrArg Matrix.conjTranspose hdy
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hd,conjTranspose_zero] at ht'
    rw [hY, Matrix.mul_assoc,ht',mul_zero]
  have hh : Dᴴ * D = 0 := by
    rw [hd]
    change (P-Q)*D = 0
    rw [sub_mul,hpd,hqd,sub_zero]
  exact sub_eq_zero.mp (zero_of_gram (X := D) (by rw [hh,trace_zero,Complex.zero_re]))

variable [DecidableEq n]

def Un (A : M) : Prop := Aᴴ * A = 1

theorem Un.right {A : M} (h : Un A) : A * Aᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp h

theorem Un.adj {A : M} (h : Un A) : Un Aᴴ := by
  rw [Un,conjTranspose_conjTranspose,h.right]

theorem Un.mul {A B : M} (h : Un A) (g : Un B) : Un (A*B) := by
  rw [Un,conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ Aᴴ, show Aᴴ * A = 1 from h,
    Matrix.mul_one]
  exact g

/-- Equation (2.3). -/
def Rel (H K J R : M) : Prop := Un R ∧ Positive (Rᴴ*K) ∧ J*R = -(R*H)

theorem polar_square {H K J R : M} (h : Rel H K J R) :
    (Rᴴ*K)*(Rᴴ*K) = Kᴴ*K := by
  calc
    _ = (Rᴴ*K)ᴴ * (Rᴴ*K) := by rw [h.2.1.hermitian]
    _ = Kᴴ*K := by rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Kᴴ R,h.1.right,Matrix.mul_one]

theorem polar_unique {H K J R V : M} (r : Rel H K J R) (v : Rel H K J V) :
    Rᴴ*K = Vᴴ*K := positive_root_unique r.2.1 v.2.1 ((polar_square r).trans (polar_square v).symm)


/-- The algebraic conditions on a cosine-sine pair. -/
structure CS (C S : M) : Prop where
  hc : Cᴴ = C
  hs : Sᴴ = S
  comm : C*S = S*C
  circle : C*C + S*S = 1
  pos : Positive (S*C + C*S)

def diag2 (A B : M) : W := fromBlocks A 0 0 B

def Z : W := diag2 (1 : M) (-1)

def core (C S : M) : W := fromBlocks C (-S) S C

def obs (U : W) : W := U * Z * Uᴴ

theorem diag_unitary {A B : M} : Un (diag2 A B) ↔ Un A ∧ Un B := by
  unfold Un diag2
  rw [fromBlocks_conjTranspose,fromBlocks_multiply,← fromBlocks_one,fromBlocks_inj]
  simp

theorem CS.unitary {C S : M} (cs : CS C S) : Un (core C S) := by
  unfold Un core
  rw [fromBlocks_conjTranspose,fromBlocks_multiply,← fromBlocks_one,fromBlocks_inj]
  simp [cs.hc,cs.hs,cs.comm,cs.circle,add_comm (S*S) (C*C)]

theorem obs_right_diag (U : W) {A B : M} (ha : Un A) (hb : Un B) :
    obs (U * diag2 A B) = obs U := by
  have hx : diag2 A B * Z * (diag2 A B)ᴴ = Z := by
    simp [diag2,Z,fromBlocks_multiply,fromBlocks_conjTranspose,ha.right,hb.right]
  unfold obs
  rw [conjTranspose_mul,Matrix.mul_assoc U,← Matrix.mul_assoc, Matrix.mul_assoc U,
    hx]

theorem CS.obs_left {C S : M} (cs : CS C S) (A B : M) :
    obs (diag2 A B * core C S) =
      fromBlocks (A*(C*C-S*S)*Aᴴ) (B*(S*C+C*S)*Aᴴ)ᴴ
        (B*(S*C+C*S)*Aᴴ) (-(B*(C*C-S*S)*Bᴴ)) := by
  have hc : core C S * Z * (core C S)ᴴ =
      fromBlocks (C*C-S*S) (S*C+C*S) (S*C+C*S) (-(C*C-S*S)) := by
    simp [core,Z,diag2,fromBlocks_multiply,fromBlocks_conjTranspose,cs.hc,cs.hs,sub_eq_add_neg,add_comm,
      cs.comm]
  unfold obs
  rw [conjTranspose_mul,Matrix.mul_assoc (diag2 A B),← Matrix.mul_assoc,
    Matrix.mul_assoc (diag2 A B),hc]
  simp [diag2,fromBlocks_multiply,fromBlocks_conjTranspose,cs.hc,cs.hs,cs.comm,Matrix.mul_assoc]
  rw [← neg_sub (C*C) (S*S),neg_mul,mul_neg]

/-- The relative matrix A₁ A₀ᴴ passes all three tests when the compressed
blocks are in CSD coordinates. -/
theorem necessity {A B D T : M} (ha : Un A) (hb : Un B) (ht : Positive T) :
    Rel (A*D*Aᴴ) (B*T*Aᴴ) (-(B*D*Bᴴ)) (B*Aᴴ) := by
  have h1 : (B*Aᴴ)ᴴ * (B*T*Aᴴ) = A*T*Aᴴ := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc A Bᴴ B,show Bᴴ*B = 1 from hb, Matrix.mul_one]
  refine ⟨hb.mul ha.adj, ?_, ?_⟩
  · rw [h1]
    obtain ⟨X,rfl⟩ := ht
    refine ⟨X*Aᴴ, ?_⟩
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  · rw [neg_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (B*D) Bᴴ B,show Bᴴ*B = 1 from hb, Matrix.mul_one,
      Matrix.mul_assoc B Aᴴ A,show Aᴴ*A = 1 from ha, Matrix.mul_one]

theorem from_csd {A B C S P Q H K J : M} {U : W}
    (cs : CS C S) (ha : Un A) (hb : Un B) (hp : Un P) (hq : Un Q)
    (hu : U = diag2 A B * core C S * diag2 P Q)
    (ho : obs U = fromBlocks H Kᴴ K J) :
    Rel H K J (B*Aᴴ) := by
  rw [hu, obs_right_diag _ hp hq,cs.obs_left,fromBlocks_inj] at ho
  rw [← ho.1,← ho.2.2.1,← ho.2.2.2]
  exact necessity ha hb cs.pos


omit [Fintype n] [DecidableEq n] in
private theorem zero_of_neg {X : M} (h : -X = X) : X = 0 := by
  ext i j
  have h' : -(X i j) = X i j := congrArg (fun A : M => A i j) h
  exact (neg_eq_self ℂ ℂ).mp h'

theorem commutes_Z {U : W} (h : U * Z = Z * U) :
    ∃ A B : M, U = diag2 A B := by
  have haux (A B C D : M) (hh : fromBlocks A B C D * Z = Z * fromBlocks A B C D) :
      ∃ X Y : M, fromBlocks A B C D = diag2 X Y := by
    simp [Z,diag2,fromBlocks_multiply,fromBlocks_inj] at hh
    exact ⟨A,D,by rw [zero_of_neg hh.1,zero_of_neg hh.2.symm]; rfl⟩
  rw [← fromBlocks_toBlocks U]
  apply haux
  rw [fromBlocks_toBlocks]
  exact h

/-- Equal observables give a right quotient consisting of two unitary blocks. -/
theorem right_quotient {U V : W} (hu : Un U) (hv : Un V) (h : obs U = obs V) :
    ∃ P Q : M, Un P ∧ Un Q ∧ U = V * diag2 P Q := by
  have hz : (Vᴴ*U) * Z = Z * (Vᴴ*U) := by
    calc
      _ = Vᴴ * obs U * U := by
        unfold obs
        rw [Matrix.mul_assoc Vᴴ _ U, Matrix.mul_assoc (U*Z) Uᴴ, show Uᴴ*U = 1 from hu,
          Matrix.mul_one, Matrix.mul_assoc]
      _ = Vᴴ * obs V * U := by rw [h]
      _ = _ := by
        unfold obs
        simp only [← Matrix.mul_assoc, show Vᴴ*V = 1 from hv, Matrix.one_mul]
  obtain ⟨P,Q,hpq⟩ := commutes_Z hz
  have hu' := hv.adj.mul hu
  rw [hpq,diag_unitary] at hu'
  refine ⟨P,Q,hu'.1,hu'.2,?_⟩
  rw [← hpq,← Matrix.mul_assoc,hv.right,Matrix.one_mul]

/-- Reconstruction of *all* (2.3) solutions, using only a single reference CSD.
The second output factor is R A, including at repeated or endpoint angles. -/
theorem reconstruct {A B C S P Q H K J R : M} {U : W}
    (cs : CS C S) (ha : Un A) (hb : Un B) (hp : Un P) (hq : Un Q)
    (hu : U = diag2 A B * core C S * diag2 P Q)
    (ho : obs U = fromBlocks H Kᴴ K J) (hr : Rel H K J R) :
    Un (R*A) ∧ (R*A)*Aᴴ = R ∧
    ∃ P' Q' : M, Un P' ∧ Un Q' ∧ U = diag2 A (R*A) * core C S * diag2 P' Q' := by
  have hv := from_csd cs ha hb hp hq hu ho
  have hk := polar_unique hr hv
  have hb' := hr.1.mul ha
  refine ⟨hb',by rw [Matrix.mul_assoc,ha.right,Matrix.mul_one],?_⟩
  have hu' : Un U := by
    rw [hu]
    exact ((diag_unitary.mpr ⟨ha,hb⟩).mul cs.unitary).mul (diag_unitary.mpr ⟨hp,hq⟩)
  apply right_quotient hu' ((diag_unitary.mpr ⟨ha,hb'⟩).mul cs.unitary)
  have hh := ho
  rw [hu,obs_right_diag _ hp hq,cs.obs_left,fromBlocks_inj] at hh
  have he : (R*A)*(S*C+C*S)*Aᴴ = K := by
    rw [← hh.2.2.1,conjTranspose_mul,conjTranspose_conjTranspose] at hk
    have hx := congrArg (fun X : M => R*X) hk
    dsimp only at hx
    rw [← Matrix.mul_assoc,hr.1.right,Matrix.one_mul] at hx
    rw [← hh.2.2.1,hx]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (R*A) Bᴴ B,show Bᴴ*B = 1 from hb,Matrix.mul_one]
  have hj : -((R*A)*(C*C-S*S)*(R*A)ᴴ) = J := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc R A,Matrix.mul_assoc R _ Aᴴ,
      hh.1,← neg_mul,← hr.2.2,Matrix.mul_assoc,hr.1.right,Matrix.mul_one]
  rw [ho,cs.obs_left,he,hj,hh.1]


/-- The stabilizer has only the freedoms commuting with the diagonal D and
fixing the image of the nonnegative diagonal T. -/
theorem residual_iff {A B D T R : M} (ha : Un A) (hb : Un B) (ht : Positive T) :
    Rel (A*D*Aᴴ) (B*T*Aᴴ) (-(B*D*Bᴴ)) R ↔
      ∃ X : M, Un X ∧ D*X = X*D ∧ X*T = T ∧ R = B*X*Aᴴ := by
  constructor
  · intro hr
    have hk := polar_unique hr (necessity (D := D) ha hb ht)
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc (A*Bᴴ),
        ← Matrix.mul_assoc (A*Bᴴ), Matrix.mul_assoc A Bᴴ B, show Bᴴ*B = 1 from hb,
        Matrix.mul_one] at hk
    have hk' := congrArg (fun Y : M => R*Y*A) hk
    dsimp only at hk'
    rw [← Matrix.mul_assoc R Rᴴ, hr.1.right, Matrix.one_mul, Matrix.mul_assoc (B*T),
      show Aᴴ*A = 1 from ha, Matrix.mul_one, Matrix.mul_assoc R _ A,
      Matrix.mul_assoc (A*T),show Aᴴ*A = 1 from ha, Matrix.mul_one] at hk'
    refine ⟨Bᴴ * R * A, (hb.adj.mul hr.1).mul ha, ?_, ?_, ?_⟩
    · have hj := hr.2.2
      rw [neg_mul,neg_inj] at hj
      have h := congrArg (fun Y : M => Bᴴ*Y*A) hj
      dsimp only at h
      simp only [← Matrix.mul_assoc] at h
      rw [show Bᴴ*B = 1 from hb, Matrix.one_mul, Matrix.mul_assoc _ Aᴴ A,
          show Aᴴ*A = 1 from ha, Matrix.mul_one] at h
      simpa only [Matrix.mul_assoc] using h
    · rw [Matrix.mul_assoc,Matrix.mul_assoc,← hk',← Matrix.mul_assoc,
        show Bᴴ*B = 1 from hb, Matrix.one_mul]
    · simp only [← Matrix.mul_assoc]
      rw [hb.right,Matrix.one_mul,Matrix.mul_assoc,ha.right,Matrix.mul_one]
  · rintro ⟨X,hx,hd,hxT,rfl⟩
    have h := necessity (D := D) ha (hb.mul hx) ht
    have hB : B*X*D*(B*X)ᴴ = B*D*Bᴴ := by
      rw [conjTranspose_mul,Matrix.mul_assoc B X,← hd,← Matrix.mul_assoc B D,
        ← Matrix.mul_assoc,Matrix.mul_assoc (B*D) X, hx.right, Matrix.mul_one]
    rw [hB,Matrix.mul_assoc B X T, hxT] at h
    exact h

theorem fixes_nonzero_iff (t : n → ℂ) (X : M) :
    X * diagonal t = diagonal t ↔
      ∀ i j, t j ≠ 0 → X i j = (1 : M) i j := by
  constructor
  · intro h i j hj
    have he := congrArg (fun Y : M => Y i j) (h.trans (Matrix.one_mul _).symm)
    dsimp only at he
    rw [mul_diagonal,mul_diagonal] at he
    exact mul_right_cancel₀ hj he
  · intro h
    conv_rhs => rw [← Matrix.one_mul (diagonal t)]
    ext i j
    rw [mul_diagonal,mul_diagonal]
    by_cases hj : t j = 0
    · simp [hj]
    · rw [h i j hj]

theorem separates_eigenspaces_iff (d : n → ℂ) (X : M) :
    diagonal d * X = X * diagonal d ↔ ∀ i j, d i ≠ d j → X i j = 0 := by
  constructor
  · intro h i j hn
    have he := congrArg (fun Y : M => Y i j) h
    dsimp only at he
    rw [diagonal_mul,mul_diagonal,mul_comm (X i j)] at he
    by_contra hx
    exact hn (mul_right_cancel₀ hx he)
  · intro h
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases he : d i = d j
    · rw [he,mul_comm]
    · simp [h i j he]

theorem unique_interior {A B D R : M} {t : n → ℂ}
    (ha : Un A) (hb : Un B) (ht : Positive (diagonal t)) (hi : ∀ j, t j ≠ 0)
    (hr : Rel (A*D*Aᴴ) (B*diagonal t*Aᴴ) (-(B*D*Bᴴ)) R) : R = B*Aᴴ := by
  obtain ⟨X,_,_,hfix,rfl⟩ := (residual_iff ha hb ht).mp hr
  have hu : X = 1 := by
    ext i j
    exact (fixes_nonzero_iff t X).mp hfix i j (hi j)
  rw [hu, Matrix.mul_one]


/-- Nonnegative diagonal C and S on the unit circle give the required CS
hypotheses, with an explicit Gram factor for the off-diagonal block. -/
theorem cs_diagonal (c s : n → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, 0 ≤ s i)
    (hcirc : ∀ i, c i ^ 2 + s i ^ 2 = 1) :
    CS (diagonal fun i => (c i : ℂ)) (diagonal fun i => (s i : ℂ)) := by
  constructor
  · rw [diagonal_conjTranspose]
    apply congrArg (fun q : n → ℂ => diagonal q)
    funext i
    simp [Pi.star_apply,Complex.star_def]
  · rw [diagonal_conjTranspose]
    apply congrArg (fun q : n → ℂ => diagonal q)
    funext i
    simp [Pi.star_apply,Complex.star_def]
  · rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    apply congrArg (fun q : n → ℂ => diagonal q)
    funext i
    rw [mul_comm]
  · rw [diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_add,← diagonal_one]
    apply congrArg (fun q : n → ℂ => diagonal q)
    funext i
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,← pow_two,← pow_two,
      hcirc i,Complex.ofReal_one]
  · refine ⟨diagonal (fun i => (Real.sqrt (s i * c i + c i * s i) : ℂ)),?_⟩
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_add,
      diagonal_conjTranspose,diagonal_mul_diagonal]
    apply congrArg (fun q : n → ℂ => diagonal q)
    funext i
    rw [Pi.star_apply,Complex.star_def,Complex.conj_ofReal,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_mul,
      Real.mul_self_sqrt (add_nonneg (mul_nonneg (hs i) (hc i)) (mul_nonneg (hc i) (hs i)))]

/-- The only free columns in fixes_nonzero_iff correspond exactly to
c²-s² = ±1. They are separated by separates_eigenspaces_iff. -/
theorem endpoint_iff (c s : ℝ) (h : c^2 + s^2 = 1) :
    s*c + c*s = 0 ↔ c^2 - s^2 = 1 ∨ c^2 - s^2 = -1 := by
  constructor
  · intro he
    have hm : s*c = 0 := by linarith
    rcases mul_eq_zero.mp hm with h0|h0
    · left; rw [h0] at h ⊢; linarith
    · right; rw [h0] at h ⊢; linarith
  · rintro (hp|hm)
    · have hz : s = 0 := by nlinarith
      simp [hz]
    · have hz : c = 0 := by nlinarith
      simp [hz]

/-- Exact algebraic fiber characterization, for any input carrying one reference CSD. -/
theorem relative_fiber_iff {A B C S P Q H K J R : M} {U : W}
    (cs : CS C S) (ha : Un A) (hb : Un B) (hp : Un P) (hq : Un Q)
    (hu : U = diag2 A B * core C S * diag2 P Q)
    (ho : obs U = fromBlocks H Kᴴ K J) :
    Rel H K J R ↔ ∃ B' P' Q' : M,
      Un B' ∧ Un P' ∧ Un Q' ∧ U = diag2 A B' * core C S * diag2 P' Q' ∧ R = B'*Aᴴ := by
  constructor
  · intro hr
    obtain ⟨hb',he,P',Q',hp',hq',hh⟩ := reconstruct cs ha hb hp hq hu ho hr
    exact ⟨R*A,P',Q',hb',hp',hq',hh,he.symm⟩
  · rintro ⟨B',P',Q',hb',hp',hq',hh,rfl⟩
    exact from_csd cs ha hb' hp' hq' hh ho

theorem compressed_square {U : W} {H K J R : M}
    (hu : Un U) (ho : obs U = fromBlocks H Kᴴ K J) (hr : Rel H K J R) :
    (Rᴴ*K)*(Rᴴ*K) = 1 - H*H := by
  have hz : (Z : W)*Z = 1 := by
    rw [Z,diag2,fromBlocks_multiply,← fromBlocks_one,fromBlocks_inj]
    simp
  have ht : obs U * obs U = 1 := by
    unfold obs
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (U*Z) Uᴴ U,show Uᴴ*U = 1 from hu,Matrix.mul_one,
      Matrix.mul_assoc U Z Z,hz,Matrix.mul_one,hu.right]
  rw [ho,fromBlocks_multiply,← fromBlocks_one,fromBlocks_inj] at ht
  rw [polar_square hr,eq_sub_iff_add_eq,add_comm,ht.1]

end SU8.Fiber

