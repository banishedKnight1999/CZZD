import SU8.EigenColumns
import SU8.SingularColumns
import SU8.ColumnQuartic

/-! At a double singularity a whole block column is singular.
Each such column determines a common zero of the two quartics. -/
open Matrix Polynomial SU8.PolarPolynomial SU8.TransferK SU8.SpinChart SU8.Quartic
open SU8.BranchSeries
noncomputable section
namespace SU8.RotatedBlocks
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

variable {i g t u z ω μ : ℂ} {V Vc : M 8 ℂ} {x : Vec ℂ} {d : Split ℂ}

theorem Balanced.column_tests {W : ℂ} (h : Balanced d W ω (μ^2)) (hm : μ ≠ 0)
    (hk : (lower d ω).det = 0) (hj : (lower d (-ω)).det = 0)
    {a b c e : ℂ}
    (hp : rotated ω d * image V t a c = μ • image V t a c)
    (hn : rotated ω d * image V t b e = (-μ) • image V t b e) :
    let A := (compress (blocks V) 1 t a c).det
    let B := (compress (blocks V) 1 t b e).det
    let C := (compress (blocks V) (-t) 1 a c).det
    let D := (compress (blocks V) (-t) 1 b e).det
    A*D = 0 ∧ B*C = 0 ∧ C*D = 0 ∧ A*B = 0 := by
  obtain ⟨ha,hc⟩ := eigen_blocks hp
  obtain ⟨hb,hd⟩ := eigen_blocks hn
  have hf := singular_top (μ:=μ) h.zero.1 h.cubics.1
    (by rw [← h.law.left,det_mul,hj,zero_mul])
  have hg := singular_top (μ:=μ) h.zero.2 h.cubics.2
    (by rw [← h.law.right,det_mul,hk,zero_mul])
  have l := column_pair hm hf hj ha hb
  rw [add_comm] at hc hd
  have r := column_pair hm hg hk hc hd
  exact ⟨l.1,(mul_comm _ _).trans r.1,r.2,l.2⟩

theorem quartic_test (hi : i^2 = -1) (h : Reciprocal V Vc g) (hg : g ≠ 0)
    (ht : Chart z ω t u) (hw : ω ≠ 0) (hx : normSq x ≠ 0)
    (hd : d = split z (obs i V Vc x))
    (hb : Balanced d (square z) ω (scale ℂ^4*ω^2*(g^2*normSq x)))
    (hk : (lower d ω).det = 0) (hj : (lower d (-ω)).det = 0) :
    BlockProducts (eval z (FourthForm.resultant V)) := by
  obtain ⟨κ,hκ⟩ := IsAlgClosed.exists_pow_nat_eq (normSq x) zero_lt_two
  have hn : κ ≠ 0 := fun he => hx (by rw [← hκ,he];norm_num)
  let μ := scale ℂ^2*ω*g*κ
  have hm : μ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num [scale]) hw) hg) hn
  have hm₂ : μ^2 = scale ℂ^4*ω^2*(g^2*normSq x) := by
    unfold μ;rw [← hκ];ring
  rw [← hm₂] at hb
  obtain ⟨a,c,ac,ha⟩ := choose_col hi hκ hn
  obtain ⟨b,e,be,hb'⟩ := choose_col hi (show (-κ)^2 = normSq x by rw [neg_sq,hκ]) (neg_ne_zero.mpr hn)
  have hp := col_eigen h ht ha
  have hq := col_eigen h ht hb'
  rw [← hd] at hp hq
  rw [mul_neg] at hq
  obtain ⟨ad,bc,cd,ab⟩ := hb.column_tests hm hk hj hp hq
  exact ⟨_,_,_,_,ad,bc,cd,ab,FourthForm.column ht hw ac,FourthForm.column ht hw be⟩

end SU8.RotatedBlocks
