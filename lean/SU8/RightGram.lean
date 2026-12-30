import SU8.RightCoords
import SU8.QuatLift

open Matrix SU8.Word SU8.Cartan SU8.Junction SU8.Fiber
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightAlignment
set_option maxHeartbeats 1200000

theorem real2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
theorem real3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
attribute [simp] real2 real3
def block (X Y : Col) : Single := quatW X + Complex.I • quatW Y

theorem quat_combo (c d : ℝ) (X Y : Col) :
    quatW (combo c d X Y) = (c:ℂ) • quatW X + (d:ℂ) • quatW Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatW,quat,spin,combo,Complex.star_def] <;> ring

theorem quat_pure (q k : Col) (h : k 0 = 0) :
    quatW (pureMul q k) = quatW q * quatW k := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatW,quat,spin,pureMul,fourQ,h,Complex.star_def,Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem quat_nonzero {k : Col} (h : k ≠ 0) : quatW k ≠ 0 := by
  intro hz
  have ha := congrArg (fun A : Single => A 0 0) hz
  have hb := congrArg (fun A : Single => A 0 1) hz
  have h₀ := congrArg Complex.re ha
  have h₁ := congrArg Complex.im hb
  have h₂ := congrArg Complex.re hb
  have h₃ := congrArg Complex.im ha
  simp [quatW,quat,spin] at h₀ h₁ h₂ h₃
  apply h;funext i
  fin_cases i <;> simp [h₀,h₁,h₂,h₃]

theorem gram (X Y : Col) :
    (block X Y)ᴴ * block X Y =
      (tot X Y:ℂ) • (1:Single) + (-Complex.I/2) • quatW (kp X Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [block,quatW,quat,spin,tot,dot,Fin.sum_univ_four,kp,skew,
      Complex.star_def,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.div_re,Complex.div_im,Complex.normSq_apply] <;> ring

theorem gram_delta (X Y U V : Col) (h : tot X Y = tot U V) :
    (block X Y)ᴴ * block X Y - (block U V)ᴴ * block U V =
      (-Complex.I) • quatW (minusGram X Y U V) := by
  have he : minusGram X Y U V = combo (1/2) (-1/2) (kp X Y) (kp U V) := by
    funext i;unfold minusGram combo;ring
  rw [gram,gram,h,he,quat_combo,add_sub_add_left_eq_sub,smul_add,smul_smul,smul_smul]
  push_cast
  rw [show -Complex.I*(1/2)= -Complex.I/2 by ring,
      show -Complex.I*(-1/2)= -(-Complex.I/2) by ring,neg_smul,sub_eq_add_neg]

theorem block_left (X Y : Col) :
    (block X Y * (block X Y)ᴴ) * quatW X = quatW X * ((block X Y)ᴴ * block X Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply] <;>
    simp [block,quatW,quat,spin,Complex.star_def] <;> ring

theorem block_right (X Y : Col) :
    (block X Y * (block X Y)ᴴ) * quatW Y = quatW Y * ((block X Y)ᴴ * block X Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply] <;>
    simp [block,quatW,quat,spin,Complex.star_def] <;> ring

theorem block_normal {q X Y : Col} (h : ∃ c e, q = combo c e X Y) :
    (block X Y * (block X Y)ᴴ) * quatW q = quatW q * ((block X Y)ᴴ * block X Y) := by
  obtain ⟨c,e,rfl⟩ := h
  rw [quat_combo,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,block_left,block_right]

def scalarRow (t : Col) : Col := ![t 0, -t 1, -t 2, -t 3]

theorem trq (t q : Col) : (trace (quatW t * quatW q)).re = 2 * dot (scalarRow t) q := by
  simp [trace,quatW,quat,spin,scalarRow,dot,Fin.sum_univ_four,Matrix.mul_apply,
    Fin.sum_univ_two,Complex.star_def];ring

theorem equiv_trace {t q k R : Col} {X Y U V : Col}
    (h : tot X Y = tot U V) (hk : k = minusGram X Y U V)
    (hr : dot (scalarRow t) R = 0) (hb : ∃ b, ∀ i, pureMul q k i = b * R i) :
    (trace (quatW t * quatW q *
      ((block X Y)ᴴ * block X Y - (block U V)ᴴ * block U V))).im = 0 := by
  have hk0 : k 0 = 0 := by rw [hk];change (0-0)/2 = (0:ℝ);ring
  obtain ⟨b,he⟩ := hb
  have hd : dot (scalarRow t) (pureMul q k) = 0 := by
    calc
      _ = b * dot (scalarRow t) R := by
        unfold dot;rw [Finset.mul_sum]
        apply Finset.sum_congr rfl;intro i _;rw [he];ring
      _ = 0 := by rw [hr,mul_zero]
  rw [gram_delta _ _ _ _ h, ← hk, Matrix.mul_smul,Matrix.mul_assoc,← quat_pure _ _ hk0,
    trace_smul, smul_eq_mul]
  simp [trq,hd]

theorem bare_formula (s u d t R : Col)
    (hs : ∀ i, s i ≠ 0) (hu : dot s s = 1)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (hp : ∃ S C κ, phaseLaw u d S C κ ∧ S^2+C^2=1)
    (hr : R = cof s d) (hc : dot (scalarRow t) R = 0) :
    let w := projected s u d
    let r := quatW (normalize4 (shared s u d))
    dot w w = 1 ∧ dot s w = 0 ∧ r ∈ SU B ∧
      (let C := block (colX s w u d) (colY s w u d)
       let D := block (colX s (-w) u d) (colY s (-w) u d)
       (C*Cᴴ)*r = r*(Cᴴ*C) ∧ (D*Dᴴ)*r = r*(Dᴴ*D) ∧
       (trace (quatW t * r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D) := by
  let w := projected s u d
  let q := normalize4 (shared s u d)
  obtain ⟨hw,ho,hq,hX,hY,hk,hb⟩ := coords_formula s u d R hs hu hd hp hr
  have h : tot (colX s w u d) (colY s w u d) = tot (colX s (-w) u d) (colY s (-w) u d) := by
    simp only [tot,dot,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    simp only [colX,colY,Pi.neg_apply];ring
  refine ⟨hw,ho,quatW_su hq,block_normal hX,block_normal hY,
      equiv_trace h rfl hc hb,?_⟩
  exact sub_ne_zero.mp ((gram_delta _ _ _ _ h).symm ▸
    smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (quat_nonzero hk))

theorem bare (s u d t R : Col)
    (hs : ∀ i, s i ≠ 0) (hu : dot s s = 1)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (hp : ∃ S C κ, phaseLaw u d S C κ ∧ S^2+C^2=1)
    (hr : R = cof s d) (hc : dot (scalarRow t) R = 0) :
    ∃ w : Col, ∃ r : Single, dot w w = 1 ∧ dot s w = 0 ∧ r ∈ SU B ∧
      (let C := block (colX s w u d) (colY s w u d)
       let D := block (colX s (-w) u d) (colY s (-w) u d)
       (C*Cᴴ)*r = r*(Cᴴ*C) ∧ (D*Dᴴ)*r = r*(Dᴴ*D) ∧
       (trace (quatW t * r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D) := by
  exact ⟨_,_,bare_formula s u d t R hs hu hd hp hr hc⟩

end SU8.RightAlignment
