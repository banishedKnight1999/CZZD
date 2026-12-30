import SU8.TracePhase
import SU8.RightConj

/-! The two rotations use the same ordering of the conjugate
eigenvalues. A scalar rotation uses the identity basis. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.GateRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
def spinBasis (U : Single) := if spinVec U = 0 then 1 else axes U 0

theorem spinBasis_special (U : Single) : spinBasis U ∈ SU B := by
  unfold spinBasis;split
  · exact (SU B).one_mem
  exact axes_special _ _

variable {U V : Single}

theorem spinBasis_eq (u : U ∈ SU B) : cov (spinBasis U) U = rotZ (PauliVector.phase U) := by
  rw [← axes_rotation u 0]
  by_cases b : spinVec U = 0
  · have h (T : Single) (v : T ∈ SU B) : cov T U = U := by
      rw [scalar_matrix u b,cov,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
        show Tᴴ*T=1 from uu v]
    rw [h _ (spinBasis_special _),h _ (axes_special _ _)]
  rw [spinBasis,if_neg b]

theorem matched (u : U ∈ SU B) (v : V ∈ SU B) (t : trace U=trace V) :
    PauliVector.phase V = PauliVector.phase U := by
  have h := congrArg Complex.re t
  rw [tr2,tr2,diag_bar u,diag_bar v,Complex.add_re,Complex.add_re,Complex.conj_re,Complex.conj_re] at h
  have e : cosine V = cosine U := by unfold cosine;linarith
  have k := unit_angle v
  rw [e] at k
  have j : sine V = sine U :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
      (add_left_cancel (k.trans (unit_angle u).symm))
  rw [PauliVector.phase,PauliVector.phase,e,j]

def adjustPhase (U V : Single) (X : Pair) :=
  linear (test X (conjQ (spinBasis U) (spinBasis V) oneC))
    (test X (conjQ (spinBasis U) (spinBasis V) imaginary))

def intertwiner (U V : Single) (X : Pair) :=
  conjQ (spinBasis U) (spinBasis V) (adjustPhase U V X)

theorem intertwiner_ok (u : U ∈ SU B) (v : V ∈ SU B) (t : trace U=trace V) (X : Pair) :
    let q := intertwiner U V X
    q ∈ SU B ∧ q * U = V * q ∧ test X q = 0 := by
  have a := spinBasis_special U
  have b := spinBasis_special V
  have e := spinBasis_eq v
  rw [matched u v t] at e
  refine ⟨Sectors.su_mul (Sectors.su_mul b (zu _)) (adj a),conjugates a b (spinBasis_eq u) e _,?_⟩
  rw [intertwiner,test_split]
  exact linear_zero _ _

theorem spinBasis_cost {U : Samples → Single} (u : Ok live U) :
    Ok live (fun d => spinBasis (U d)) :=
  Ok.branch ((spinVec_cost u).eq (zero_cost live)) (Ok.one live Single)
    (axes_cost u (Ok.zero live Single))

end SU8.GateRun
