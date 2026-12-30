import SU8.SelectedAxis

/-! The first nonzero column of the input projector.
At the south pole only the second column is available. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Selection SU8.Rotation SU8.Fiber

def upperSpin (x : S2) : ℂ := Real.sqrt ((1+x.val 2)/2)
def lowerSpin (x : S2) : ℂ := if x.val 2 = -1 then 1 else transverse x / (2*upperSpin x)
def columnFrame (x : S2) := spin (upperSpin x) (lowerSpin x)

theorem column_ok (x : S2) : Un (columnFrame x) ∧ obs (columnFrame x) = bloch x := by
  unfold columnFrame
  have h := x.property
  simp [Fin.sum_univ_succ] at h
  have hl : -1 ≤ x.val 2 := by nlinarith [sq_nonneg (x.val 0),sq_nonneg (x.val 1)]
  rcases eq_or_lt_of_le hl with he|hp
  · have k : x.val 2 = -1 := he.symm
    rw [lowerSpin,if_pos k,upperSpin,k]
    simp only [add_neg_cancel,zero_div,Real.sqrt_zero,Complex.ofReal_zero]
    refine spin_of_data x 0 1 (by simp) (by simp [k]) ?_
    have h₀ : x.val 0 = 0 := by rw [← he] at h; nlinarith [sq_nonneg (x.val 1)]
    have h₁ : x.val 1 = 0 := by rw [← he] at h; nlinarith [sq_nonneg (x.val 0)]
    all_goals simp [transverse,h₀,h₁,k]
  · let t := Real.sqrt ((1+x.val 2)/2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have ht' : t^2 = (1+x.val 2)/2 := Real.sq_sqrt (by linarith)
    let a := (t:ℂ)
    let b := transverse x / (2*a)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have haq : a * conj a = (1+(x.val 2:ℂ))/2 := by
      simp only [a,Complex.conj_ofReal]
      exact_mod_cast (show t*t=(1+x.val 2)/2 by linarith)
    have hbq : b * conj b = (1-(x.val 2:ℂ))/2 := by
      unfold b
      rw [map_div₀,map_mul,map_ofNat,div_mul_div_comm,transverse_norm]
      rw [show (2*a)*(2*conj a) = 4*(a*conj a) by ring,haq]
      have hx : (1:ℂ)+x.val 2 ≠ 0 := by exact_mod_cast (show 1+x.val 2 ≠ 0 by linarith)
      field_simp
      ring
    rw [lowerSpin,if_neg hp.ne']
    refine spin_of_data x a b ?_ ?_ ?_
    · rw [haq,hbq];ring
    · rw [haq,hbq];ring
    · have hca : conj a = a := Complex.conj_ofReal _
      rw [hca]
      unfold b
      field_simp; ring

theorem transverse_cost : Ok live (fun d => transverse (axis d)) :=
  (axis_cost.val.entry 0).real.cx.add ((axis_cost.val.entry 1).real.cx.mul (Ok.I live))

theorem upper_cost : Ok live (fun d => upperSpin (axis d)) :=
  (live_sqrt (((Reg.one live).add (axis_cost.val.entry 2).real).div (Reg.two live))).cx

theorem lower_cost : Ok live (fun d => lowerSpin (axis d)) := by
  have a := (axis_cost.val.entry 2).real.eq (Reg.one live).neg
  have b : Ok live (fun _ => (2:ℂ)) := by simpa using Ok.int live ℂ 2
  apply (Ok.branch a (Ok.one live ℂ) (transverse_cost.mul (b.mul upper_cost).cinv)).congr
  intro d; simp only [lowerSpin,div_eq_mul_inv]

end SU8.CompilerRun
