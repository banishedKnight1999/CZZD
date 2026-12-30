import SU8.PolarMirror
import SU8.SpinChart

/-! Transposition acts only on the signal matrices. Both scalar
variables keep their given values, even on a non-real fibre. -/
open Matrix SU8.PolarPolynomial SU8.TransferK
noncomputable section
namespace SU8.SpinChart
set_option maxRecDepth 6500
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R]

def flip (O : Signals R) : Signals R := fun j => (O j).mirror

theorem tilt_transpose (i : R) (x : Vec R) : tilt (-i) x = (tilt i x)ᵀ := by
  simp only [tilt,gate,fromBlocks_transpose,transpose_smul,transpose_one,mul_neg,
    neg_neg,sub_eq_add_neg]

theorem obs_flip (i : R) (V Vc : M 8 R) (x : Vec R) :
    obs (-i) Vc V x = (obs i V Vc x).mirror := by
  have e (A : Full R) : extract Aᵀ = (extract A).mirror := rfl
  rw [obs,obs,← e,transpose_mul,transpose_mul,transpose_transpose,tilt_transpose,Matrix.mul_assoc]

theorem signals_flip (i : R) (V Vc : M 8 R) :
    signals (-i) Vc V = flip (signals i V Vc) :=
  funext fun _ => obs_flip _ _ _ _

theorem tx_flip (O : Signals R) : tx (flip O) = tx O := by
  funext j
  simp only [tx,flip,Blocks.mirror,← transpose_add,trace_transpose,add_comm]

theorem tz_flip (O : Signals R) : tz (flip O) = tz O := by
  funext j
  simp only [tz,flip,Blocks.mirror,← transpose_sub,trace_transpose]

theorem combine_flip (O : Signals R) (x : Vec R) :
    combine (flip O) x = (combine O x).mirror := by
  simp only [combine,flip,Blocks.mirror,Matrix.transpose_sum,transpose_smul]

theorem system_flip (z c i : R) (O : Signals R) :
    system z c (-i) (flip O) = system z c i O := by
  rw [system,tx_flip,tz_flip,combine_flip,split_mirror,neg_neg,terms_mirror,system]

theorem tilt_sum (i : R) (x : Vec R) :
    tilt i x = ∑ j, x j • tilt i (Pi.single j 1) := by
  simp only [Fin.sum_univ_three,tilt,gate,fromBlocks_smul,fromBlocks_add,smul_smul]
  simp [Pi.single_apply,sub_smul,add_smul,sub_eq_add_neg]

theorem combine_obs (i : R) (V Vc : M 8 R) (x : Vec R) :
    combine (signals i V Vc) x = obs i V Vc x := by
  conv_rhs =>
    rw [obs,tilt_sum,Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.smul_mul,Matrix.mul_smul]
  simp only [Fin.sum_univ_three,combine,signals,obs,extract]
  rfl

def join (o : Blocks R) := fromBlocks o.a o.b o.c o.d

theorem join_obs (i : R) (V Vc : M 8 R) (x : Vec R) :
    join (obs i V Vc x) = blocks V * tilt i x * (blocks Vc)ᵀ := fromBlocks_toBlocks _

end SU8.SpinChart
