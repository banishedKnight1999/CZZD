import SU8.SpecialBlocks

/-! The projected-column rule preserves reality. Multiplying
the final column by the determinant fixes orientation. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.OrderedBasis
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

open SU8.Cartan
variable {T H : M4} {c : Vec}

theorem entry_real (h : Tᴴ = Tᵀ) (i j : I4) : conj (T i j) = T i j :=
  congrFun (congrFun h j) i

theorem candidate_real (h : Tᴴ = Tᵀ) (c : Vec) (k j : I4) :
    conj (candidate T c k j) = candidate T c k j := by
  simp only [candidate,normed,residual,map_div₀,Complex.conj_ofReal]
  split <;> simp [entry_real h]

theorem update_real (h : Tᴴ = Tᵀ) (c : Vec) (k : I4) :
    (update T c k)ᴴ = (update T c k)ᵀ := by
  have b (j : I4) : conj (diff k (candidate T c k) j) = diff k (candidate T c k) j := by
    simp only [diff,axisVec,Pi.sub_apply,map_sub,candidate_real h]
    by_cases a : j=k <;> simp [a,Pi.single_apply]
  ext i j
  simp only [conjTranspose_apply,Complex.star_def,transpose_apply,update,reflect,sub_apply,
    Matrix.smul_apply,smul_eq_mul,outer,denom,map_sub,map_one,map_inv₀,map_mul,candidate_real h,b]
  simp [Matrix.one_apply]

theorem columns_real (h : Tᴴ = Tᵀ) (c : Vec) (n : ℕ) :
    (columns T c n)ᴴ = (columns T c n)ᵀ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [columns]
    split
    · rw [conjTranspose_mul,transpose_mul,ih,update_real ih]
    exact ih

def finalSign (z : ℂ) : M4 := diagonal ![1,1,1,z]

theorem finalSign_det (z : ℂ) : (finalSign z).det = z := by
  simp [finalSign,det_diagonal,Fin.prod_univ_four]

theorem finalSign_facts {z : ℂ} (hz : z*z=1) :
    Un (finalSign z) ∧ (finalSign z)ᴴ = (finalSign z)ᵀ := by
  have u : finalSign z * finalSign z = 1 := by
    rw [finalSign,diagonal_mul_diagonal,← diagonal_one]
    apply congrArg (fun v : Vec => diagonal v)
    funext i
    fin_cases i <;> simp [hz]
  have r : (finalSign z)ᴴ = (finalSign z)ᵀ := by
    rcases sq_eq_one_iff.mp (show z^2=1 by rw [sq,hz]) with rfl|rfl <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [finalSign,diagonal_apply]
  exact ⟨by rw [Un,r,show (finalSign z)ᵀ=finalSign z from diagonal_transpose _,u],r⟩

def orient (T : M4) := T * finalSign T.det

theorem orientation (u : Un T) (r : Tᴴ = Tᵀ) : Rotation4 (orient T) := by
  have h : T.det * T.det = 1 := by
    have b := congrArg Matrix.det (show Tᴴ*T=1 from u)
    rwa [r,det_mul,det_transpose,det_one] at b
  obtain ⟨a,b⟩ := finalSign_facts h
  refine ⟨u.mul a,?_,?_⟩
  · rw [orient,conjTranspose_mul,transpose_mul,r,b]
  rw [orient,det_mul,finalSign_det,h]

theorem orient_shows (u : Shows H c T) (r : Tᴴ = Tᵀ) : Shows H c (orient T) := by
  refine ⟨(orientation u.1 r).un,?_⟩
  rw [orient,← Matrix.mul_assoc,u.2,Matrix.mul_assoc,Matrix.mul_assoc T (finalSign T.det)]
  unfold finalSign
  rw [diagonal_comm]

end SU8.OrderedBasis
