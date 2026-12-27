import SU8.Recover
import SU8.Minor
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation SU8.Polar
open SU8.Physical SU8.ParamLine SU8.ChartRaw SU8.Elimination
open scoped ComplexConjugate
noncomputable section
namespace SU8.Exclusion
variable {U : M8}
abbrev Form := ℕ → ℕ → ℂ
def compress (U : M8) (a b c d : ℂ) : M4 :=
  a • (c • U.toBlocks₁₁ + d • U.toBlocks₁₂) + b • (c • U.toBlocks₂₁ + d • U.toBlocks₂₂)
def line (a b : ℂ) : Option ℂ := if a = 0 then none else some (b/a)
def scale (a b : ℂ) := if a = 0 then b^4 else a^4

def Represents (U : M8) (F : Form) :=
    ∀ t c d : ℂ, (compress U 1 t c d).det = scale c d * SU8.Minor.first F t (line c d) ∧
      (compress U (-t) 1 c d).det = scale c d * SU8.Minor.second F t (line c d)

theorem distinct {a b : ℂ} (hu : Un (spin a b)) :
    scale a b ≠ 0 ∧ scale (-(conj b)) (conj a) ≠ 0 ∧
    line a b ≠ line (-(conj b)) (conj a) := by
  have h := spin_normal hu
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro hb; simp [ha,hb] at h
    simp [scale,line,ha,hb]
  by_cases hb : b = 0
  · simp [scale,line,ha,hb]
  have hb' : -(conj b) ≠ 0 := by simp [hb]
  refine ⟨by simp [scale,ha],by rw [scale,if_neg hb'];exact pow_ne_zero 4 hb',?_⟩
  rw [line,line,if_neg ha,if_neg hb',ne_eq,Option.some.injEq]
  intro hq
  have hc := (div_eq_div_iff ha hb').mp hq
  rw [mul_neg,Complex.mul_conj,mul_comm (conj a),Complex.mul_conj] at hc
  have h0 := congrArg Complex.re hc
  simp only [Complex.neg_re,Complex.ofReal_re] at h0
  linarith

theorem product (U : M8) (t : ℝ) (a b : ℂ) :
    raw t * U * spin a b =
    fromBlocks (compress U 1 t a b) (compress U 1 t (-(conj b)) (conj a))
      (compress U (-(t:ℂ)) 1 a b) (compress U (-(t:ℂ)) 1 (-(conj b)) (conj a)) := by
  rw [Matrix.mul_assoc]
  conv_lhs => rw [←fromBlocks_toBlocks U]
  simp only [spin,raw,localGate,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,compress]

def tableRows {k : Type} [Field k] (F : ℕ → ℕ → k) (b : Bool) := (SU8.Minor.table F b).det.coeff

def deltaK {k : Type} [Field k] (F : ℕ → ℕ → k) :=
  (syl 9 9 (tableRows F true) (tableRows F false)).det


theorem unique {k : Type} [Field k] (F : ℕ → ℕ → k) (hr : deltaK F ≠ 0)
    {t : k} (ht : 1+t^2 ≠ 0) {v w : Option k}
    (ha : SU8.Minor.first F t v = 0) (hb : SU8.Minor.second F t v = 0)
    (hc : SU8.Minor.first F t w = 0) (hd : SU8.Minor.second F t w = 0) : v = w :=
  SU8.Minor.exclusion (M := tableRows F)
    (fun z b => SU8.Minor.table_at F z b) hr ht ha hb hc hd

theorem chart_regular (hu : Un U) {F : Form} (hf : Represents U F)
    (hr : deltaK F ≠ 0) {t : ℝ} {x : S2} (hb : Balanced U (x,y t)) :
    (K U (x,y t)).det ≠ 0 := by
  intro hs
  have hd := singular_four_blocks (rotated_unit hu (x,y t))
    ((obs_rotated U _).trans (blocks U _)) hb.1 hb.2 hs
  obtain ⟨hi,a,b,he⟩ := AxisTheorem.input_frame x
  rw [he] at hi
  obtain ⟨hn,hq,hne⟩ := distinct hi
  let z := (1+(t:ℂ)*Complex.I)/(1+(t:ℂ)^2)
  have h0 : z ≠ 0 := by
    refine div_ne_zero ?_ (den_ne _)
    intro h
    have k := congrArg Complex.re h
    simp at k
  have h1 : z^4 ≠ 0 := pow_ne_zero _ h0
  have heq : rotated U (x,y t) = z • (raw t * U * spin a b) := by
    simp only [rotated,he,out_raw,raw,z,Matrix.smul_mul]
  rw [heq,product] at hd
  have h0' (A : M4) : (z • A).det = 0 ↔ A.det = 0 := by
    rw [det_smul, Fintype.card_fin,mul_eq_zero,or_iff_right h1]
  simp only [fromBlocks_smul,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂,h0',(hf _ _ _).1,(hf _ _ _).2,
    mul_eq_zero,or_iff_right hn,or_iff_right hq] at hd
  have ht : (1+(t:ℂ)^2) ≠ 0 := den_ne _
  exact hne (unique F hr ht
    hd.1 hd.2.2.1 hd.2.1 hd.2.2.2)

theorem regular (hu : Un U) {F : Form} (hf : Represents U F)
    (hr : deltaK F ≠ 0) : Regular U := by
  intro p hb
  obtain ⟨t,_,h|h⟩ := axis_chart p
  · have hx := chart_regular hu hf hr (t := t) (x := p.1) (h.symm ▸ hb)
    rwa [h] at hx
  · have hv : Balanced U (p.1,y t) := by rw [h]; exact (balanced_flip hu p).mpr hb
    have hx := chart_regular hu hf hr hv
    rw [h,(flip_y _ _).2.2,det_neg,det_conjTranspose] at hx
    intro hk
    simp [hk] at hx

end SU8.Exclusion
