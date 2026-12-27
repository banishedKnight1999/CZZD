import SU8.Rotation
import SU8.Junction
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Matrix.Spectrum

/-! # Real orthogonal Cartan factorization with controlled orientation
We use transpose and conjugate transpose as separate operations throughout.
In particular no genericity assumptions on the four phases are made. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection
open scoped InnerProductSpace ComplexConjugate Kronecker
noncomputable section
namespace SU8.Cartan
abbrev R4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev V4 := EuclideanSpace ℝ (Fin 4)
def re (Z : M4) : R4 := fun i j => (Z i j).re
def im (Z : M4) : R4 := fun i j => (Z i j).im

theorem parts_commute {Z : M4} (hs : Zᵀ = Z) (hu : Un Z) :
    Commute (re Z) (im Z) := by
  change re Z * im Z = im Z * re Z
  ext i j
  have he (a b : Fin 4) : Z a b = Z b a := congrArg (fun A : M4 => A b a) hs
  have h := congrArg (fun A : M4 => (A i j).im) (show Zᴴ * Z = 1 from hu)
  simp only [Matrix.mul_apply,Complex.im_sum,conjTranspose_apply,Complex.star_def,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,neg_mul,← sub_eq_add_neg,
    Finset.sum_sub_distrib,Matrix.one_apply,apply_ite Complex.im,
    Complex.one_im,Complex.zero_im,ite_self] at h
  simp only [Matrix.mul_apply,re,im,he i]
  exact sub_eq_zero.mp h

theorem parts_symmetric {Z : M4} (hs : Zᵀ = Z) :
    (re Z).IsHermitian ∧ (im Z).IsHermitian := by
  have he (a b : Fin 4) : Z a b = Z b a := congrArg (fun A : M4 => A b a) hs
  constructor <;> unfold Matrix.IsHermitian <;> ext i j <;>
    simp [re,im,he j i]

open Module.End

set_option maxHeartbeats 1000000 in
theorem joint_real {A B : R4} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Commute A B) :
    ∃ (O : R4) (u v : Fin 4 → ℝ), Oᵀ * O = 1 ∧
      A * O = O * diagonal u ∧ B * O = O * diagonal v := by
  classical
  have hA := Matrix.isHermitian_iff_isSymmetric.mp ha
  have hB := Matrix.isHermitian_iff_isSymmetric.mp hb
  have he : Commute (toEuclideanLin A) (toEuclideanLin B) :=
    hc.map (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℝ (Fin 4)))
  let I := Module.End.Eigenvalues (toEuclideanLin B) × Module.End.Eigenvalues (toEuclideanLin A)
  let V (i : I) := eigenspace (toEuclideanLin A) i.2.val ⊓ eigenspace (toEuclideanLin B) i.1.val
  have ho : OrthogonalFamily ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ := by
    intro i j hij
    apply hA.orthogonalFamily_eigenspace_inf_eigenspace hB
      (i := (i.1.val,i.2.val)) (j := (j.1.val,j.2.val))
    intro h
    exact hij (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
  have hm : DirectSum.IsInternal V := by
    rw [ho.isInternal_iff, Submodule.orthogonal_eq_bot_iff]
    apply top_unique
    rw [← hA.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hB he]
    refine iSup_le fun a => iSup_le fun b => ?_
    by_cases h : eigenspace (toEuclideanLin A) a = ⊥
    · rw [h,bot_inf_eq]; exact bot_le
    by_cases k : eigenspace (toEuclideanLin B) b = ⊥
    · rw [k,inf_bot_eq]; exact bot_le
    exact le_iSup V (⟨b,hasEigenvalue_iff.mpr k⟩,⟨a,hasEigenvalue_iff.mpr h⟩)

  have hn : Module.finrank ℝ V4 = 4 := finrank_euclideanSpace
  let b := hm.subordinateOrthonormalBasis hn ho
  let k (j : Fin 4) := hm.subordinateOrthonormalBasisIndex hn j ho
  let O : R4 := fun i j => b j i
  have eig (j : Fin 4) :
      toEuclideanLin A (b j) = (k j).2.val • b j ∧
      toEuclideanLin B (b j) = (k j).1.val • b j := by
    have hh := hm.subordinateOrthonormalBasis_subordinate hn j ho
    exact ⟨Module.End.mem_eigenspace_iff.mp hh.1,Module.End.mem_eigenspace_iff.mp hh.2⟩
  have fill (C : R4) (f : Fin 4 → ℝ)
      (h : ∀ j, toEuclideanLin C (b j) = f j • b j) :
      C * O = O * diagonal f := by
    ext i j
    rw [mul_diagonal,mul_comm]
    exact congrArg (fun w : V4 => w i) (h j)
  refine ⟨O,fun j => (k j).2.val,fun j => (k j).1.val,?_,fill _ _ (fun j => (eig j).1),
    fill _ _ (fun j => (eig j).2)⟩
  ext i j
  have h := orthonormal_iff_ite.mp b.orthonormal j i
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
  rw [Matrix.one_apply]
  by_cases hij : i=j
  · rw [if_pos hij]; rw [if_pos hij.symm] at h; exact h
  · rw [if_neg hij]; rw [if_neg (Ne.symm hij)] at h; exact h

theorem joint_complex {Z : M4} (hs : Zᵀ = Z) (hu : Un Z) :
    ∃ (O : M4) (d : Fin 4 → ℂ), Un O ∧ Oᴴ = Oᵀ ∧ Z * O = O * diagonal d := by
  obtain ⟨ha,hb⟩ := parts_symmetric hs
  obtain ⟨W,u,v,hw,he,hf⟩ := joint_real ha hb (parts_commute hs hu)
  let O : M4 := fun i j => W i j
  let d : Fin 4 → ℂ := fun j => ⟨u j,v j⟩
  have hr : Oᴴ = Oᵀ := by ext i j; simp [O]
  refine ⟨O,d,?_,hr,?_⟩
  · rw [Un,hr]
    ext i j
    have h := congrArg (fun A : R4 => (A i j : ℂ)) hw
    by_cases hij : i=j <;> simpa [hij,O,Matrix.mul_apply,Matrix.one_apply] using h
  · ext i j
    rw [mul_diagonal]
    apply Complex.ext
    · have h := congrArg (fun A : R4 => A i j) he
      dsimp only at h
      rw [mul_diagonal] at h
      simpa [O,d,Matrix.mul_apply,re] using h
    · have h := congrArg (fun A : R4 => A i j) hf
      dsimp only at h
      rw [mul_diagonal] at h
      simpa [O,d,Matrix.mul_apply,im] using h


structure Rotation4 (Q : M4) : Prop where
  un : Un Q
  real : Qᴴ = Qᵀ
  det : Q.det = 1

def signDiag (z : ℂ) : M4 := diagonal ![z,1,1,1]

theorem sign_det (z : ℂ) : (signDiag z).det = z := by
  simp [signDiag,det_diagonal,Fin.prod_univ_four]

theorem diagonal_comm (f g : Fin 4 → ℂ) :
    diagonal f * diagonal g = diagonal g * diagonal f := by
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg (fun d : Fin 4 → ℂ => diagonal d) (funext (fun _ => mul_comm _ _))

theorem sign_laws {z : ℂ} (hz : z*z=1) :
    Un (signDiag z) ∧ (signDiag z)ᴴ = (signDiag z)ᵀ ∧ signDiag z * signDiag z = 1 := by
  have hs : signDiag z * signDiag z = 1 := by
    rw [signDiag,diagonal_mul_diagonal]
    have h : (fun i => ![z,1,1,1] i * ![z,1,1,1] i) = (fun _ => (1:ℂ)) := by
      funext i
      fin_cases i <;> simp [hz]
    rw [h,diagonal_one]
  have hr : (signDiag z)ᴴ = (signDiag z)ᵀ := by
    rcases sq_eq_one_iff.mp (show z^2=1 by rw [sq,hz]) with rfl|rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [signDiag,diagonal_apply]
  exact ⟨by rw [Un,hr,show (signDiag z)ᵀ=signDiag z from diagonal_transpose _,hs],hr,hs⟩

theorem oriented {Z : M4} (hs : Zᵀ = Z) (hu : Un Z) :
    ∃ (O : M4) (d : Fin 4 → ℂ), Rotation4 O ∧ Z * O = O * diagonal d := by
  obtain ⟨O,d,ho,hr,he⟩ := joint_complex hs hu
  have h : O.det * O.det = 1 := by
    have hh := congrArg Matrix.det (show Oᴴ * O = 1 from ho)
    rwa [hr,det_mul,det_transpose,det_one] at hh
  obtain ⟨hu',hr',_⟩ := sign_laws h
  refine ⟨O * signDiag O.det,d,⟨ho.mul hu',?_,?_⟩,?_⟩
  · rw [conjTranspose_mul,transpose_mul,hr,hr']
  · rw [det_mul,sign_det,h]
  · rw [← Matrix.mul_assoc,he,Matrix.mul_assoc,Matrix.mul_assoc O (signDiag O.det)]
    unfold signDiag
    rw [diagonal_comm]

theorem diag_un (d : Fin 4 → ℂ) : Un (diagonal d) ↔ ∀ i, ‖d i‖ = 1 := by
  have h : (diagonal d)ᴴ = diagonal (fun i => conj (d i)) := by
    ext i j
    by_cases he : i=j
    · subst j; simp [Complex.star_def]
    · simp [diagonal_apply,he,Ne.symm he]
  rw [Un,h,diagonal_mul_diagonal,← diagonal_one,diagonal_injective.eq_iff,funext_iff]
  constructor
  · intro H i
    have hi := H i
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm] at hi
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    exact_mod_cast (by simpa using hi : (↑(‖d i‖^2) : ℂ) = ↑((1:ℝ)^2))
  · intro H i
    rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,H,one_pow,Complex.ofReal_one]

theorem signed_root (f : Fin 4 → ℂ) (hu : Un (diagonal f)) (hd : (diagonal f).det = 1) :
    ∃ d : Fin 4 → ℂ, Un (diagonal d) ∧ (diagonal d).det = 1 ∧
      diagonal d * diagonal d = diagonal f := by
  have hf := (diag_un f).mp hu
  choose z hz using fun i => Rotation.circle_root ⟨f i,hf i⟩
  let u (i : Fin 4) : ℂ := (z i).val
  let D := diagonal u
  have hD : Un D := (diag_un _).mpr fun i => (z i).property
  have h₂ : D * D = diagonal f := by
    rw [show D=diagonal u by rfl,diagonal_mul_diagonal]
    exact congrArg (fun w : Fin 4 → ℂ => diagonal w) (funext hz)
  have hdet : D.det * D.det = 1 := by rw [← det_mul,h₂,hd]
  obtain ⟨hs,_,ht⟩ := sign_laws hdet
  let s : Fin 4 → ℂ := ![D.det,1,1,1]
  refine ⟨fun i => u i * s i,?_,?_,?_⟩
  · rw [← diagonal_mul_diagonal]; exact hD.mul hs
  · rw [← diagonal_mul_diagonal,det_mul]
    change D.det * (signDiag D.det).det = 1
    rw [sign_det,hdet]
  · rw [← diagonal_mul_diagonal]
    have eq : signDiag D.det * D = D * signDiag D.det := diagonal_comm _ _
    change D * signDiag D.det * (D * signDiag D.det) = diagonal f
    rw [← Matrix.mul_assoc,Matrix.mul_assoc D (signDiag D.det) D,eq,← Matrix.mul_assoc,
      Matrix.mul_assoc (D*D),ht,Matrix.mul_one,h₂]


theorem trans_un {U : M4} (hu : Un U) : Un Uᵀ := by
  have h := congrArg Matrix.transpose hu.right
  rw [transpose_mul,transpose_one] at h
  exact h

theorem orthogonal_real {O : M4} (hu : Un O) (ho : Oᵀ * O = 1) : Oᴴ = Oᵀ := by
  calc
    _ = Oᵀ * O * Oᴴ := by rw [ho,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,hu.right,Matrix.mul_one]

theorem real_cartan (W : M4) (hu : Un W) (hd : W.det = 1) :
    ∃ (L R : M4) (d : Fin 4 → ℂ), Rotation4 L ∧ Rotation4 R ∧
      Un (diagonal d) ∧ (diagonal d).det = 1 ∧ W = L * diagonal d * R := by
  let Z := Wᵀ * W
  have hs : Zᵀ = Z := by rw [show Z = Wᵀ * W from rfl,transpose_mul,transpose_transpose]
  obtain ⟨O,f,ho,he⟩ := oriented hs ((trans_un hu).mul hu)
  have ho' : Oᴴ * O = 1 := ho.un
  have hf : diagonal f = Oᴴ * Z * O := by
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,ho',Matrix.one_mul]
  have hf' : Un (diagonal f) := hf.symm ▸ ((ho.un.adj.mul ((trans_un hu).mul hu)).mul ho.un)
  have hdet : (diagonal f).det = 1 := by
    rw [hf,ho.real,det_mul,det_mul,det_transpose,ho.det,show Z = Wᵀ * W from rfl,
      det_mul,det_transpose,hd,one_mul,one_mul,one_mul]
  obtain ⟨d,hD,hdetD,h2⟩ := signed_root f hf' hdet
  let D := diagonal d
  let L := W * O * Dᴴ
  have hL : Un L := (hu.mul ho.un).mul hD.adj
  have hDD : Dᴴ * D = 1 := hD
  have hDdet : (Dᴴ).det = 1 := by
    have h := congrArg Matrix.det hDD
    rw [det_mul,show D.det=1 from hdetD,mul_one,det_one] at h
    exact h
  have hdt : (Dᴴ)ᵀ = Dᴴ := by
    ext i j
    by_cases hij : i=j
    · subst j; rfl
    · simp [D,diagonal_apply,hij,Ne.symm hij]
  have hM : (W * O)ᵀ * (W * O) = D * D := by
    rw [show D = diagonal d from rfl,h2,hf,ho.real,transpose_mul]
    unfold Z
    simp only [Matrix.mul_assoc]
  have hOrt : Lᵀ * L = 1 := by
    unfold L
    rw [transpose_mul,hdt,Matrix.mul_assoc,← Matrix.mul_assoc (W * O)ᵀ,hM,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hDD,Matrix.one_mul,hD.right]
  refine ⟨L,Oᵀ,d,⟨hL,orthogonal_real hL hOrt,?_⟩,⟨trans_un ho.un,?_,?_⟩,hD,hdetD,?_⟩
  · rw [show L=W * O * Dᴴ from rfl,det_mul,det_mul,hd,ho.det,hDdet,one_mul,one_mul]
  · rw [← ho.real,conjTranspose_conjTranspose,ho.real,transpose_transpose]
  · rw [det_transpose,ho.det]
  · change W = W * O * Dᴴ * D * Oᵀ
    rw [Matrix.mul_assoc (W * O) Dᴴ D,hDD,Matrix.mul_one,
      Matrix.mul_assoc,← ho.real,ho.un.right,Matrix.mul_one]


/-! A four-step proof of the reflection representation. A step may skip
a column that is already fixed. This also handles the identity. -/
abbrev Rv := Fin 4 → ℝ
def mirror (w : Rv) : R4 := 1 - Matrix.of (fun i j => 2 * w i * w j)
def unitVec (w : Rv) : Prop := (∑ i, w i * w i) = 1

theorem mirror_act (w : Rv) (A : R4) (i j : Fin 4) :
    (mirror w * A) i j = A i j - 2 * w i * (∑ k, w k * A k j) := by
  rw [mirror,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,Matrix.mul_apply,
    Finset.mul_sum]
  simp only [Matrix.of_apply,mul_assoc]

theorem mirror_square {w : Rv} (hw : unitVec w) : mirror w * mirror w = 1 := by
  ext i j
  rw [mirror_act]
  have h : (∑ k, w k * mirror w k j) = -w j := by
    simp only [mirror,Matrix.sub_apply,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib,
      Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    unfold unitVec at hw
    simp only [Fin.sum_univ_four] at hw ⊢
    linear_combination -2 * w j * hw
  rw [h,mirror,Matrix.sub_apply,Matrix.of_apply]
  ring

theorem mirror_sym (w : Rv) : (mirror w)ᵀ = mirror w := by
  ext i j
  rw [mirror,transpose_sub,transpose_one]
  simp only [Matrix.sub_apply,transpose_apply,of_apply]
  ring

def Fixed (A : R4) (n : ℕ) := ∀ j : Fin 4, j.val < n → ∀ i, A i j = (1:R4) i j

theorem reduce_step {A : R4} (ha : Aᵀ * A = 1)
    (j : Fin 4) (hprev : Fixed A j.val) :
    Fixed A (j.val+1) ∨ ∃ w, unitVec w ∧ Fixed (mirror w * A) (j.val+1) := by
  let d (k : Fin 4) := A k j - (1:R4) k j
  by_cases he : ∀ i, A i j = (1:R4) i j
  · left
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h|h
    · exact hprev k h
    · rw [Fin.ext h]; exact he
  right
  have col (k : Fin 4) : (∑ i, A i j * A i k) = (1:R4) j k :=
    congrArg (fun M : R4 => M j k) ha
  have dpos : 0 < ∑ i, d i * d i := by
    push_neg at he
    obtain ⟨i,hi⟩ := he
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,
      mul_self_pos.mpr (sub_ne_zero.mpr hi)⟩
  let r := Real.sqrt (∑ i, d i * d i)
  have rp : 0 < r := Real.sqrt_pos.mpr dpos
  have rs : r^2 = ∑ i, d i * d i := Real.sq_sqrt dpos.le
  let w : Rv := fun i => d i / r
  have hw : unitVec w := by
    simp only [unitVec,w,div_mul_div_comm,← Finset.sum_div]
    rw [← rs,← pow_two]
    exact div_self (pow_ne_zero _ rp.ne')
  have dd : (∑ k, d k * d k) = 2 * ∑ k, d k * A k j := by
    have h₁ : (∑ k, (1:R4) k j * (1:R4) k j) = (1:R4) j j := by simp [Matrix.one_apply]
    have h₂ := col j
    simp only [d,Fin.sum_univ_four] at h₁ h₂ ⊢
    linear_combination h₁ - h₂
  refine ⟨w,hw,?_⟩
  intro k hk i
  rw [mirror_act]
  simp only [w,div_mul_eq_mul_div,← Finset.sum_div]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with lt|eq
  · have hzero : (∑ l, d l * A l k) = 0 := by
      have hh : A j k = 0 := by
        rw [hprev k lt,Matrix.one_apply,if_neg (by omega)]
      simp only [d,sub_mul,Finset.sum_sub_distrib,col]
      simp [Matrix.one_apply,show j ≠ k by omega,hh]
    rw [hzero,zero_div,mul_zero,sub_zero,hprev k lt]
  · rw [Fin.ext eq]
    have t := rs.trans dd
    have ne := rp.ne'
    field_simp
    dsimp only [d] at t ⊢
    linear_combination (A i j - (1:R4) i j) * t

theorem mirrors_induction (P : R4 → Prop) (hi : P 1)
    (hs : ∀ w, unitVec w → ∀ A, P A → P (mirror w * A))
    (A : R4) (ha : Aᵀ * A = 1) : P A := by
  suffices ∀ n : ℕ, ∀ X : R4, Xᵀ * X = 1 → Fixed X (4-n) → P X by
    exact this 4 A ha (by intro k h; omega)
  intro n
  induction n with
  | zero =>
    intro X _ he
    have eq : X = 1 := by ext i j; exact he j j.isLt i
    rw [eq]; exact hi
  | succ n ih =>
    intro X hx hf
    let j : Fin 4 := ⟨4-(n+1),by omega⟩
    have hle : 4-n ≤ j.val+1 := by simp only [j]; omega
    rcases reduce_step hx j hf with h|⟨w,hw,h⟩
    · exact ih X hx fun k hk => h k (lt_of_lt_of_le hk hle)
    have he : (mirror w * X)ᵀ * (mirror w * X) = 1 := by
      rw [transpose_mul,mirror_sym,Matrix.mul_assoc,← Matrix.mul_assoc (mirror w),
        mirror_square hw,Matrix.one_mul,hx]
    have hp := hs w hw _ (ih _ he fun k hk => h k (lt_of_lt_of_le hk hle))
    rwa [← Matrix.mul_assoc,mirror_square hw,Matrix.one_mul] at hp


open SU8.Word
abbrev Pair := Matrix P P ℂ
abbrev Single := Matrix B B ℂ
abbrev Mixed := Matrix P (Fin 4) ℂ
def swap : Pair := Matrix.of fun i j => if i.swap = j then 1 else 0
def embed : R4 →+* M4 := Complex.ofRealHom.mapMatrix

theorem swap_act {n : Type} (U : Matrix P n ℂ) (i : P) (j : n) :
    (swap * U) i j = U i.swap j := by
  simp [swap,Matrix.mul_apply,ite_mul]

theorem swap_square : swap * swap = 1 := by
  ext i j
  rw [swap_act]
  simp [swap,Matrix.one_apply]

theorem swap_tensor (A B' : Single) :
    swap * (A ⊗ₖ B') = (B' ⊗ₖ A) * swap := by
  ext i j
  rw [swap_act]
  have he (k : P) : k.swap = j ↔ k = j.swap := by
    constructor
    · intro h; rw [← h,Prod.swap_swap]
    · intro h; rw [h,Prod.swap_swap]
  simp [Matrix.mul_apply,swap,kroneckerMap_apply,he,mul_ite,mul_comm]

theorem quad2 (a b c d : ℂ) : ![a,b,c,d] 2 = c := rfl
theorem quad3 (a b c d : ℂ) : ![a,b,c,d] 3 = d := rfl
attribute [local simp] quad2 quad3

theorem swap_det : swap.det = -1 := by
  let e : P ≃ Fin 4 := finProdFinEquiv
  let W : M4 := !![1,0,0,0;0,0,1,0;0,1,0,0;0,0,0,1]
  have eq : swap = W.submatrix e e := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
  rw [eq,det_submatrix_equiv_self,det_succ_row_zero,Finset.sum_eq_single 0]
  · have hh : W.submatrix Fin.succ (0:Fin 4).succAbove = !![0,1,0;1,0,0;0,0,1] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hh,show W 0 0 = 1 from rfl]
    have e (a b c : ℂ) : ![a,b,c] 2 = c := rfl
    norm_num [det_fin_three,e]
    rfl
  · intro i _ hi
    have h : W 0 i = 0 := by fin_cases i <;> first | rfl | exact False.elim (hi rfl)
    rw [h,mul_zero,zero_mul]
  · simp

def base : Mixed := Matrix.of fun i =>
  if i.1=0 then
    if i.2=0 then ![0,-1,Complex.I,0] else ![-Complex.I,0,0,1]
  else
    if i.2=0 then ![Complex.I,0,0,1] else ![0,1,Complex.I,0]

def magic : Mixed := ((Real.sqrt 2 / 2 : ℝ) : ℂ) • base

theorem magic_gram : magicᴴ * magic = 1 := by
  have he : baseᴴ * base = (2:ℂ) • (1:M4) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
        base,Matrix.one_apply,Complex.star_def,Complex.I_mul_I]
  have h : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (↑(Real.sqrt 2 / 2 : ℝ) * (2:ℂ)) = 1 := by
    exact_mod_cast (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] :
      Real.sqrt 2 / 2 * (Real.sqrt 2 / 2 * 2) = 1)
  rw [magic,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,mul_assoc,h,one_smul]

theorem magic_cogram : magic * magicᴴ = 1 := by
  have he : base * baseᴴ = (2:ℂ) • (1:Pair) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_four,base,Matrix.one_apply,
        Complex.star_def,Complex.I_mul_I,Prod.ext_iff]
  have h : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (↑(Real.sqrt 2 / 2 : ℝ) * (2:ℂ)) = 1 := by
    exact_mod_cast (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] :
      Real.sqrt 2 / 2 * (Real.sqrt 2 / 2 * 2) = 1)
  rw [magic,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,mul_assoc,h,one_smul]

def quatW (w : Rv) := quat (w 0) (w 1) (w 2) (w 3)
theorem quatW_su {w : Rv} (hw : unitVec w) : quatW w ∈ SU B := by
  apply quat_su
  simpa only [pow_two,unitVec,Fin.sum_univ_four] using hw

set_option maxHeartbeats 2000000 in
theorem mirror_local {w : Rv} (hw : unitVec w) :
    base * embed (mirror w) = (quatW w ⊗ₖ (quatW w)ᴴ) * (swap * base) := by
  simp only [unitVec,Fin.sum_univ_four] at hw
  ext ⟨i,j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> apply Complex.ext <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,Fintype.sum_prod_type,Fin.sum_univ_two,
      base,embed,mirror,Matrix.one_apply,quatW,quat,spin,kroneckerMap_apply,
      swap,Complex.star_def] <;>
    first | ring1 | linear_combination hw | linear_combination -hw


def IsLocal (X : Pair) := ∃ A B' : Single, A ∈ SU B ∧ B' ∈ SU B ∧ X = A ⊗ₖ B'

theorem local_det {X : Pair} (h : IsLocal X) : X.det = 1 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact (mem_specialUnitaryGroup_iff.mp (tensor_su ha hb)).2

theorem local_step {L X : Pair} (hl : IsLocal L) (hx : IsLocal X) :
    ∃ Z, IsLocal Z ∧ (L * swap) * X = Z * swap := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hl
  obtain ⟨c,d,hc,hd,rfl⟩ := hx
  refine ⟨_,⟨a*d,b*c,(SU B).mul_mem ha hd,(SU B).mul_mem hb hc,rfl⟩,?_⟩
  rw [Matrix.mul_assoc,swap_tensor,← Matrix.mul_assoc,← mul_kronecker_mul]

theorem lift_all (A : R4) (ha : Aᵀ * A = 1) :
    ∃ X, IsLocal X ∧ (base * embed A = X * base ∨ base * embed A = X * swap * base) := by
  refine mirrors_induction (fun A => ∃ X, IsLocal X ∧
    (base * embed A = X * base ∨ base * embed A = X * swap * base)) ?_ ?_ A ha
  · refine ⟨1,⟨1,1,(SU B).one_mem,(SU B).one_mem,one_kronecker_one.symm⟩,Or.inl ?_⟩
    rw [map_one,Matrix.mul_one,Matrix.one_mul]
  · rintro w hw C ⟨X,hx,h⟩
    let L : Pair := quatW w ⊗ₖ (quatW w)ᴴ
    have hq := quatW_su hw
    have hq' : (quatW w)ᴴ ∈ SU B := by
      rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hq ⊢
      rw [conjTranspose_conjTranspose,det_conjTranspose,hq.2,star_one]
      exact ⟨Matrix.mul_eq_one_comm.mp hq.1,rfl⟩
    obtain ⟨Z,hz,he⟩ := local_step (L:=L) ⟨_,_,hq,hq',rfl⟩ hx
    have e : base * embed (mirror w * C) = (L * swap) * (base * embed C) := by
      rw [map_mul,← Matrix.mul_assoc,mirror_local hw]
      unfold L
      simp only [Matrix.mul_assoc]
    refine ⟨Z,hz,?_⟩
    rcases h with h|h
    · right; rw [e,h,← Matrix.mul_assoc,he]
    · left
      rw [e,h,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc Z,
        swap_square,Matrix.mul_one]

theorem shadow {O : M4} (h : Rotation4 O) :
    ∃ A : R4, Aᵀ * A = 1 ∧ embed A = O := by
  have eq : embed (re O) = O := by
    ext i j
    have hr := congrArg (fun M : M4 => (M j i).im) h.real
    simp [Complex.star_def] at hr
    apply Complex.ext
    · rfl
    · change ((↑(O i j).re : ℂ)).im = _
      rw [Complex.ofReal_im]
      linarith
  refine ⟨re O,?_,eq⟩
  have he : embed ((re O)ᵀ * re O) = 1 := by
    rw [map_mul,show embed (re O)ᵀ = (embed (re O))ᵀ from rfl,eq,
      ← h.real,show Oᴴ * O = 1 from h.un]
  rw [← map_one embed] at he
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : M4 => M i j) he)


def toBell (U : Pair) : M4 := magicᴴ * U * magic
def toPair (W : M4) : Pair := magic * W * magicᴴ

theorem det_rect (A : Mixed) (B' : Matrix (Fin 4) P ℂ) :
    (A * B').det = (B' * A).det := by
  let e : P ≃ Fin 4 := finProdFinEquiv
  let t := Equiv.refl P
  have h := Matrix.det_mul_comm (A.submatrix t e) (B'.submatrix e t)
  rw [submatrix_mul_equiv,submatrix_mul_equiv,det_submatrix_equiv_self,
    det_submatrix_equiv_self] at h
  exact h

theorem pair_mul (U V : M4) : toPair (U * V) = toPair U * toPair V := by
  unfold toPair
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc magicᴴ magic,magic_gram,Matrix.one_mul]

theorem pair_bell (U : Pair) : toPair (toBell U) = U := by
  unfold toPair toBell
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,magic_cogram,Matrix.one_mul,
    Matrix.mul_assoc,magic_cogram,Matrix.mul_one]

theorem pair_det (W : M4) : (toPair W).det = W.det := by
  rw [toPair,det_rect,← Matrix.mul_assoc,magic_gram,Matrix.one_mul]

theorem bell_det (U : Pair) : (toBell U).det = U.det := by
  rw [← pair_det,pair_bell]

theorem bell_unit {U : Pair} (h : Un U) : Un (toBell U) := by
  unfold Un toBell
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc magic magicᴴ,magic_cogram,Matrix.one_mul,
    ← Matrix.mul_assoc Uᴴ U,show Uᴴ * U = 1 from h,Matrix.one_mul,magic_gram]

theorem lift_rotation {O : M4} (h : Rotation4 O) : IsLocal (toPair O) := by
  obtain ⟨A,ha,rfl⟩ := shadow h
  obtain ⟨X,hx,he⟩ := lift_all A ha
  have eq (Y : Pair) (hy : base * embed A = Y * base) : toPair (embed A) = Y := by
    have hm : magic * embed A = Y * magic := by
      rw [magic,Matrix.smul_mul,Matrix.mul_smul,hy]
    rw [toPair,hm,Matrix.mul_assoc,magic_cogram,Matrix.mul_one]
  rcases he with he|he
  · rw [eq _ he]; exact hx
  · have bad := congrArg Matrix.det (eq _ he)
    rw [pair_det,h.det,det_mul,local_det hx,swap_det] at bad
    norm_num at bad


def signs (x y z : S1) : Fin 4 → ℂ :=
  ![conj x.val * conj y.val * conj z.val, conj x.val * y.val * z.val,
    x.val * conj y.val * z.val, x.val * y.val * conj z.val]

theorem norm_cancel {a : ℂ} (h : ‖a‖ = 1) : conj a * a = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,h,one_pow,Complex.ofReal_one]

theorem signs_prod (x y z : S1) :
    (diagonal (signs x y z)).det = 1 := by
  rw [det_diagonal,Fin.prod_univ_four]
  change (conj x.val * conj y.val * conj z.val) * (conj x.val * y.val * z.val) *
      (x.val * conj y.val * z.val) * (x.val * y.val * conj z.val) = 1
  calc
    _ = (conj x.val * x.val)^2 * (conj y.val * y.val)^2 * (conj z.val * z.val)^2 := by ring
    _ = 1 := by rw [norm_cancel x.property,norm_cancel y.property,norm_cancel z.property];norm_num

theorem signed_circles (d : Fin 4 → ℂ)
    (hu : Un (diagonal d)) (hd : (diagonal d).det = 1) :
    ∃ x y z, d = signs x y z := by
  have hn := (diag_un d).mp hu
  have root (j : Fin 4) : ∃ w : S1, w.val * w.val = conj (d 0 * d j) :=
    Rotation.circle_root ⟨conj (d 0 * d j),by simp [norm_mul,hn]⟩
  obtain ⟨x,hx⟩ := root 1
  obtain ⟨y,hy⟩ := root 2
  let z : S1 := ⟨conj (d 0 * x.val * y.val),by simp [norm_mul,hn,x.property,y.property]⟩
  have h0 : signs x y z 0 = d 0 := by
    change conj x.val * conj y.val * conj (conj (d 0 * x.val * y.val)) = _
    rw [starRingEnd_self_apply]
    calc
      _ = d 0 * (conj x.val * x.val) * (conj y.val * y.val) := by ring
      _ = _ := by rw [norm_cancel x.property,norm_cancel y.property,mul_one,mul_one]
  have h1 : signs x y z 1 = d 1 := by
    change conj x.val * y.val * conj (d 0 * x.val * y.val) = _
    rw [map_mul,map_mul]
    calc
      _ = conj (x.val * x.val) * conj (d 0) * (conj y.val * y.val) := by rw [map_mul];ring
      _ = d 1 := by rw [hx,starRingEnd_self_apply,norm_cancel y.property,mul_one,
        mul_comm (d 0),mul_assoc,mul_comm (d 0),norm_cancel (hn _),mul_one]
  have h2 : signs x y z 2 = d 2 := by
    change x.val * conj y.val * conj (d 0 * x.val * y.val) = _
    rw [map_mul,map_mul]
    calc
      _ = conj (y.val * y.val) * conj (d 0) * (conj x.val * x.val) := by rw [map_mul];ring
      _ = d 2 := by rw [hy,starRingEnd_self_apply,norm_cancel x.property,mul_one,
        mul_comm (d 0),mul_assoc,mul_comm (d 0),norm_cancel (hn _),mul_one]
  have h : (diagonal d).det = (diagonal (signs x y z)).det := hd.trans (signs_prod x y z).symm
  rw [det_diagonal,det_diagonal,Fin.prod_univ_four,Fin.prod_univ_four,h0,h1,h2] at h
  have nz (i : Fin 4) : d i ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  have h3 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (nz 2)) h
  refine ⟨x,y,z,?_⟩
  funext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3


def pauliX : Single := !![0,1;1,0]
def pauliY : Single := !![0,-Complex.I;Complex.I,0]
def pauliZ : Single := !![1,0;0,-1]
def interaction (S : Single) (z : S1) : Pair :=
  (z.val.re : ℂ) • (1:Pair) + ((z.val.im : ℂ)*Complex.I) • (S ⊗ₖ S)
def signAxis (j : Fin 4) (k : Fin 4) : ℂ := if k=0 ∨ k=j then -1 else 1
def eigenCircle (j : Fin 4) (z : S1) (k : Fin 4) :=
  if k=0 ∨ k=j then conj z.val else z.val

set_option maxHeartbeats 750000 in
theorem pauli_frame :
    (pauliX ⊗ₖ pauliX) * base = base * diagonal (signAxis 1) ∧
    (pauliY ⊗ₖ pauliY) * base = base * diagonal (signAxis 2) ∧
    (pauliZ ⊗ₖ pauliZ) * base = base * diagonal (signAxis 3) := by
  refine ⟨?_,?_,?_⟩ <;> ext ⟨i,j⟩ k <;>
    rw [mul_diagonal] <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [base,pauliX,pauliY,pauliZ,signAxis,Matrix.mul_apply,kroneckerMap_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Complex.I_mul_I] <;>
    first | rw [if_pos (by decide)] | rw [if_neg (by decide)]

theorem spin_interaction (j : Fin 4) (S : Single) (z : S1)
    (he : (S ⊗ₖ S) * base = base * diagonal (signAxis j)) :
    toPair (diagonal (eigenCircle j z)) = interaction S z := by
  have hg : (S ⊗ₖ S) * magic = magic * diagonal (signAxis j) := by
    rw [magic,Matrix.smul_mul,Matrix.mul_smul,he]
  have h : interaction S z * magic = magic * diagonal (eigenCircle j z) := by
    rw [interaction,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,hg]
    ext i k
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,mul_diagonal,mul_diagonal]
    have hc := congrArg (starRingEnd ℂ) (Complex.re_add_im z.val)
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I] at hc
    by_cases e : k=0 ∨ k=j
    · rw [signAxis,eigenCircle,if_pos e,if_pos e,← hc,smul_eq_mul,smul_eq_mul];ring
    · rw [signAxis,eigenCircle,if_neg e,if_neg e,smul_eq_mul,smul_eq_mul]
      calc
        _ = magic i k * ((z.val.re:ℂ) + z.val.im * Complex.I) := by ring
        _ = _ := by rw [Complex.re_add_im]
  rw [toPair,← h,Matrix.mul_assoc,magic_cogram,Matrix.mul_one]

def central (x y z : S1) :=
  interaction pauliX x * interaction pauliY y * interaction pauliZ z

theorem central_exact (x y z : S1) :
    toPair (diagonal (signs x y z)) = central x y z := by
  have he : diagonal (signs x y z) =
      diagonal (eigenCircle 1 x) * diagonal (eigenCircle 2 y) * diagonal (eigenCircle 3 z) := by
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    apply congrArg (fun f : Fin 4 → ℂ => diagonal f)
    funext k; fin_cases k <;> rfl
  rw [he,pair_mul,pair_mul,spin_interaction _ _ _ pauli_frame.1,
    spin_interaction _ _ _ pauli_frame.2.1,spin_interaction _ _ _ pauli_frame.2.2,central]

/-- Signed Cartan decomposition (7.2) on actual two-qubit matrices. -/
theorem signed_cartan (U : Pair) (hu : U ∈ SU P) :
    ∃ (L₁ L₂ R₁ R₂ : Single) (x y z : S1),
      L₁ ∈ SU B ∧ L₂ ∈ SU B ∧ R₁ ∈ SU B ∧ R₂ ∈ SU B ∧
      U = (L₁ ⊗ₖ L₂) * central x y z * (R₁ ⊗ₖ R₂) := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hu
  obtain ⟨L,R,d,hl,hr,hD,hd,he⟩ := real_cartan (toBell U) (bell_unit hu.1)
    ((bell_det _).trans hu.2)
  obtain ⟨x,y,z,rfl⟩ := signed_circles d hD hd
  obtain ⟨a,b,ha,hb,hL⟩ := lift_rotation hl
  obtain ⟨c,e,hc,hf,hR⟩ := lift_rotation hr
  refine ⟨a,b,c,e,x,y,z,ha,hb,hc,hf,?_⟩
  rw [← pair_bell U,he,pair_mul,pair_mul,hL,hR,central_exact]


/-- Congruence step from (7.5) with the inverse Cartan diagonal to (7.7).
The additional symmetry of the second local factor is needed only later. -/
theorem symmetric_pair {D B' L R Q₀ Q₁ J : Pair}
    (hD : Un D) (hs : Dᵀ = D) (hl : Un L)
    (hb : Dᴴ * B' * D = B'ᵀ) (hq : Q₁ = L * D * R * Q₀)
    (hj : Jᵀ = J) (hi : J * J = 1) :
    let F := L * B' * (Rᵀ)ᴴ
    let K := J * Q₀ᵀ * Fᴴ * Q₁
    K = J * Kᵀ * J := by
  have hb' := congrArg Matrix.conjTranspose hb
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    show (B'ᵀ)ᴴ = (B'ᴴ)ᵀ by rfl] at hb'
  have eq : (B'ᴴ * D)ᵀ = B'ᴴ * D := by
    rw [transpose_mul,hs,← hb',← Matrix.mul_assoc,hD.right,Matrix.one_mul]
  have aux : J * Q₀ᵀ * (L * B' * (Rᵀ)ᴴ)ᴴ * Q₁ =
      J * ((R * Q₀)ᵀ * (B'ᴴ * D) * (R * Q₀)) := by
    rw [hq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Lᴴ L,show Lᴴ * L = 1 from hl,Matrix.one_mul]
  dsimp only
  rw [aux,transpose_mul J,transpose_mul _ (R * Q₀),transpose_mul _ (B'ᴴ * D),eq,hj,transpose_transpose]
  simp only [Matrix.mul_assoc,hi,Matrix.mul_one]

end SU8.Cartan

