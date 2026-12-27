import SU8.ParamLine
import SU8.Physical
import SU8.Parity
import SU8.Graded
import Mathlib.Tactic.Module
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation SU8.Polar
open scoped ComplexConjugate
noncomputable section
namespace SU8.ChartRaw
abbrev Vec := Fin 3 → ℝ
def signal (U : M8) (v : Vec) : M8 :=
  let c := (v 0:ℂ) + (v 1:ℂ)*Complex.I
  U * localGate (v 2) (conj c) c (-(v 2:ℂ)) * Uᴴ

def obsMap (U : M8) : Vec →ₗ[ℝ] M8 where
  toFun := signal U
  map_add' v w := by
    simp only [signal,Pi.add_apply,Complex.ofReal_add,add_mul,add_add_add_comm
      (v 0:ℂ) (w 0:ℂ),map_add,neg_add,localGate,add_smul,← fromBlocks_add,
      Matrix.mul_add,Matrix.add_mul]
  map_smul' a v := by
    simp only [signal,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      Complex.real_smul]
    rw [mul_assoc (a:ℂ) _ Complex.I,← mul_add,map_mul,Complex.conj_ofReal,← mul_neg]
    rw [← Complex.coe_smul (E := M8)]
    rw [← Matrix.smul_mul,← Matrix.mul_smul]
    simp only [localGate,fromBlocks_smul,smul_smul]

def raw (t : ℝ) := localGate 1 t (-(t:ℂ)) 1
def data (U : M8) (t : ℝ) : Vec →ₗ[ℝ] M8 where
  toFun v := raw t * obsMap U v * (raw t)ᴴ
  map_add' v w := by simp only [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' a v := by simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

def top (U : M8) (t : ℝ) : Vec →ₗ[ℝ] M4 where
  toFun v := (data U t v).toBlocks₁₁
  map_add' v w := by rw [map_add]; rfl
  map_smul' a v := by rw [map_smul]; rfl

def low (U : M8) (t : ℝ) : Vec →ₗ[ℝ] M4 where
  toFun v := (data U t v).toBlocks₂₁
  map_add' v w := by rw [map_add]; rfl
  map_smul' a v := by rw [map_smul]; rfl


theorem expand (A B C D : M4) (t : ℝ) :
    raw t * fromBlocks A B C D * (raw t)ᴴ =
      fromBlocks (A + (t:ℂ) • C + (t:ℂ) • (B + (t:ℂ) • D))
        ((-(t:ℂ)) • (A + (t:ℂ) • C) + (B + (t:ℂ) • D))
        ((-(t:ℂ)) • A + C + (t:ℂ) • ((-(t:ℂ)) • B + D))
        ((-(t:ℂ)) • ((-(t:ℂ)) • A + C) + ((-(t:ℂ)) • B + D)) := by
  rw [raw,local_adj]
  simp only [localGate,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,map_neg,Complex.conj_ofReal,map_one,one_smul]

theorem explicit (U : M8) (v : Vec) (t : ℝ) :
    let O := obsMap U v
    let A := O.toBlocks₁₁
    let B := O.toBlocks₁₂
    let C := O.toBlocks₂₁
    let D := O.toBlocks₂₂
    top U t v = A + (t:ℂ) • (C+B) + (t:ℂ)^2 • D ∧
    low U t v = C + (t:ℂ) • (D-A) - (t:ℂ)^2 • B := by
  have eq := expand (obsMap U v).toBlocks₁₁ (obsMap U v).toBlocks₁₂
    (obsMap U v).toBlocks₂₁ (obsMap U v).toBlocks₂₂ t
  rw [fromBlocks_toBlocks] at eq
  change (raw t * obsMap U v * (raw t)ᴴ).toBlocks₁₁ = _ ∧
    (raw t * obsMap U v * (raw t)ᴴ).toBlocks₂₁ = _
  rw [eq]
  simp only [toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₁]
  constructor <;> module


open SU8.ParamLine
theorem scaled (U : M8) (x : S2) (t : ℝ) :
    data U t x.val = (1+(t:ℂ)^2) • invol U (x,y t) := by
  let c := (1+(t:ℂ)*Complex.I)/(1+(t:ℂ)^2)
  have h : (1+(t:ℂ)^2) * (c * star c) = 1 := by
    dsimp only [c]
    simp only [Complex.star_def,map_div₀,map_add,map_mul,map_one,map_pow,
      Complex.conj_ofReal,Complex.conj_I]
    have ht := den_ne t
    field_simp
    left
    linear_combination -(t:ℂ)^2 * Complex.I_sq
  change raw t * (U * bloch x * Uᴴ) * (raw t)ᴴ =
    (1+(t:ℂ)^2) • (outFrame (y t).val * U * bloch x * (outFrame (y t).val * U)ᴴ)
  rw [out_raw]
  change _ = (1+(t:ℂ)^2) • ((c • raw t) * U * bloch x * ((c • raw t) * U)ᴴ)
  simp only [Matrix.smul_mul,conjTranspose_smul,Matrix.mul_smul,smul_smul,mul_comm (star c) c,h,one_smul,
    conjTranspose_mul,Matrix.mul_assoc]

theorem top_scale (U : M8) (x : S2) (t c : ℝ) :
    top U t (c • x.val) = ((c*(1+t^2):ℝ):ℂ) • H U (x,y t) := by
  rw [map_smul,← Complex.coe_smul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_one,← smul_smul]
  change (c:ℂ) • (data U t x.val).toBlocks₁₁ = _
  rw [scaled]; rfl

theorem low_scale (U : M8) (x : S2) (t c : ℝ) :
    low U t (c • x.val) = ((c*(1+t^2):ℝ):ℂ) • K U (x,y t) := by
  rw [map_smul,← Complex.coe_smul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,
    Complex.ofReal_one,← smul_smul]
  change (c:ℂ) • (data U t x.val).toBlocks₂₁ = _
  rw [scaled]; rfl

open SU8.Polar.Poly
theorem quadratic (U : M8) (v : Vec) :
    M 2 (fun t => top U t v) ∧ M 2 (fun t => low U t v) := by
  simp only [(explicit U v _).1,(explicit U v _).2]
  have h₁ : Zc 1 (fun t => (t:ℂ)) := Zc.real R.id
  have h₂ := h₁.mul h₁
  simp only [pow_two]
  exact ⟨((M.const _).add ((M.const (d := 1) _).smul h₁)).add
    ((M.const (d := 0) _).smul h₂),((M.const _).add
    ((M.const (d := 1) _).smul h₁)).sub ((M.const (d := 0) _).smul h₂)⟩


theorem tr_decomp (A : M8) : A.trace = A.toBlocks₁₁.trace + A.toBlocks₂₂.trace := by
  simp only [trace,diag_apply,Fintype.sum_sum_type]
  rfl

theorem trace_signal {U : M8} (hu : Un U) (v : Vec) :
    (obsMap U v).toBlocks₂₂.trace = -(obsMap U v).toBlocks₁₁.trace := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm,← tr_decomp]
  change (U * localGate _ _ _ _ * Uᴴ).trace = 0
  rw [trace_mul_cycle,show _ = _ from hu,Matrix.one_mul,tr_decomp]
  simp [localGate]

def vX (U : M8) : Vec := fun i => (top U 1 (Pi.single i 1)).trace.re / 2
def vZ (U : M8) : Vec := fun i => (top U 0 (Pi.single i 1)).trace.re

theorem moment_unit {U : M8} (hu : Un U) (i : Fin 3) (t : ℝ) :
    (top U t (Pi.single i 1)).trace.re =
      2*t*vX U i + (1-t^2)*vZ U i := by
  simp only [vX,vZ,(explicit U _ _).1,trace_add,trace_smul,smul_eq_mul,trace_signal hu,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,← Complex.ofReal_pow,
    Complex.neg_re,Complex.neg_im]
  ring

theorem moment {U : M8} (hu : Un U) (v : Vec) (t : ℝ) :
    (top U t v).trace.re = ∑ i, v i * (2*t*vX U i + (1-t^2)*vZ U i) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : Vec) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum,map_smul,trace_sum,trace_smul,Complex.re_sum,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,moment_unit hu]

end SU8.ChartRaw
