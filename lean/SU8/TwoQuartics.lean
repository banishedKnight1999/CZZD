import SU8.SingularQuartic

/-! Both coefficientwise conjugate quartics vanish at the same
complex slope. Transposition exchanges the two off-diagonal blocks. -/
open Matrix Polynomial SU8.PolarPolynomial SU8.SpinChart SU8.TransferK
open SU8.BranchSeries SU8.ScaledGram
noncomputable section
namespace SU8.RotatedBlocks
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {R T : Type} [CommRing R] [CommRing T] {V Vc : M 8 R} {g : R}

theorem reverse (h : Reciprocal V Vc g) : Reciprocal Vc V g := by
  have e := congrArg Matrix.transpose h.left
  have f := congrArg Matrix.transpose h.right
  rw [transpose_mul,transpose_transpose,transpose_smul,transpose_one] at e f
  exact ⟨e,f⟩

theorem parts_flip (O : Signals R) (z a : R) :
    parts (flip O) z a = (parts O z a).mirror := by
  rw [parts,axis,tx_flip,tz_flip,combine_flip,split_mirror]
  rfl

theorem lower_flip (d : Split R) (ω : R) : lower d.mirror ω = (lower d (-ω))ᵀ := by
  simp only [lower,component,Split.mirror,transpose_smul,transpose_add,transpose_neg,smul_neg,neg_smul]

theorem parts_map (φ : R →+* T) (O : Signals R) (z a : R) :
    (parts O z a).map φ = parts (SpinChart.change φ O) (φ z) (φ a) := by
  rw [parts,axis,split_map,combine_map,direction_map,tx_map,tz_map]
  rfl

theorem lower_map (φ : R →+* T) (d : Split R) (ω : R) :
    φ.mapMatrix (lower d ω) = lower (d.map φ) (φ ω) := by
  simp only [lower,component,smul_map,scale,map_ofNat,map_add,Split.map]

theorem norm_map (φ : R →+* T) (O : Signals R) (z a : R) :
    φ (normSq (axis O z a)) = normSq (axis (SpinChart.change φ O) (φ z) (φ a)) := by
  have e (x : Vec R) : φ (normSq x) = normSq (φ ∘ x) := by
    simp only [normSq,map_sum,map_pow,Function.comp_apply]
  rw [axis,e,direction_map,tx_map,tz_map,axis]

theorem singular_line {i g z a ω : ℂ} {V Vc : M 8 ℂ}
    (hi : i^2 = -1) (h : Reciprocal V Vc g) (hg : g ≠ 0)
    (hw : ω^2 = square z) (hn : ω ≠ 0) (hx : normSq (axis (signals i V Vc) z a) ≠ 0)
    (hc : (system z a i (signals i V Vc)).b = 0)
    (hk : (lower (parts (signals i V Vc) z a) ω).det = 0)
    (hj : (lower (parts (signals i V Vc) z a) (-ω)).det = 0) :
    BlockProducts (eval z (FourthForm.resultant V)) := by
  have ht := chart (by norm_num : (1/2:ℂ)*2 = 1) hw
  exact quartic_test hi h hg ht hn hx (by rw [parts,combine_obs]) (of_line hi h ht hw hc) hk hj

theorem both {i g z a ω : ℂ} {V Vc : M 8 ℂ}
    (hi : i^2 = -1) (h : Reciprocal V Vc g) (hg : g ≠ 0)
    (hw : ω^2 = square z) (hn : ω ≠ 0) (hx : normSq (axis (signals i V Vc) z a) ≠ 0)
    (hc : (system z a i (signals i V Vc)).b = 0)
    (hk : (lower (parts (signals i V Vc) z a) ω).det = 0)
    (hj : (lower (parts (signals i V Vc) z a) (-ω)).det = 0) :
    BlockProducts (eval z (FourthForm.resultant V)) ∧
    BlockProducts (eval z (FourthForm.resultant Vc)) := by
  refine ⟨singular_line hi h hg hw hn hx hc hk hj,
    singular_line (a:=a) (show (-i)^2 = -1 by rw [neg_sq,hi]) (reverse h) hg hw hn ?_ ?_ ?_ ?_⟩
  · rw [signals_flip,axis,tx_flip,tz_flip];exact hx
  · rw [signals_flip,system_flip];exact hc
  · rw [signals_flip,parts_flip,lower_flip,det_transpose];exact hj
  · rw [signals_flip,parts_flip,lower_flip,neg_neg,det_transpose];exact hk

end SU8.RotatedBlocks
