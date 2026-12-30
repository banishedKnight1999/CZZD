import SU8.FixedGrid
import SU8.CodeAccuracy

/-! Reduction to polynomial evaluation, disk isolation and ordered
sign tests. TheoremTwoBit accounts for their implementation. -/
open Matrix SU8.Reply SU8.SourceForms SU8.PaperRun SU8.IsolationDisk
open SU8.PaperTests SU8.Budget SU8.Encoding SU8.GridInterpolant SU8.Word
open SU8.PhysicalAudit SU8.Refinement
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Compiler
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

/-- The two conditions on a fixed template do not depend on precision
or the target. The local branches and the frame identities are for
the proxy produced from the saved grid. -/
theorem theorem2_reduction (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1)
    (R : Input) (U : Proxy.M 7) (hu : Uᴴ * U = 1) (hd : U.det = 1)
    (hin : ‖asMatrix R - U‖ ≤ 1/2^(precision ε+37))
    (b : Template) (degree : Degrees b) (residues : ProxyResidue.Fixed b)
    (hm : (source (tables b (precision ε) R)).branches)
    (hf : Frames (ProxyProgram.V (precision ε) R)
      (IntegralResidual.real (tables b (precision ε) R).t) (source (tables b (precision ε) R)))
    (l : List Disk) (u : Disk → ℂ)
    (isolation : Complete (equation (source (tables b (precision ε) R))) l u) :
    let p := precision ε
    let s := source (tables b p R)
    (equation s).natDegree = 294 ∧ (centres l).length ≤ 294 ∧
    (∃ z t, ProxyProgram.selected (plan b) p R l = some t ∧ Accurate t z ∧
      First (ProxyProgram.V p R) s z ∧ 0 < parameter z ∧ chart (parameter z) = z) ∧
    (∃ (w : Code p) (r : ℚ), Certifies p (asMatrix R) U w ∧
      (∃ x : Domain, matrix8 x = output w) ∧ output w ∈ SU (Fin 8) ∧ QMat (output w) ∧
      (r:ℝ) = Encoding.bound p (asMatrix R) (output w) ∧
      ‖output w - U‖ ≤ (r:ℝ) ∧ (r:ℝ) < eta p ∧ eta p ≤ ε ∧
      ∀ T : Mat8, ‖asMatrix R-T‖ ≤ 1/2^(p+37) → ‖output w-T‖ ≤ (r:ℝ)) ∧
    bits p = 63*p+569+2*Nat.log 2 (p+1) ∧
    (∀ A e G L, metered b A e G L p R l ≤
      BitCost.fast (PaperRun.bound b A e G) (e+1) (L+p+1)) ∧
    (∀ A e G L D, L ≤ D*p → metered b A e G L p R l ≤
      BitCost.fast (PaperRun.bound b A e G*(D+1)*(Nat.log 2 (D+1)+2)^(e+1)) (e+1) (p+1)) := by
  have unit : FixedProxy.certified U := ⟨hu,hd⟩
  obtain ⟨hp,he,_⟩ := precision_bounds h₀ h₁
  have hn := ProxyResidue.nodes unit hin residues
  obtain ⟨deg,n,first,⟨_,w,_,_,hw⟩,length,fee⟩ :=
    theorem2_checked hp unit hin degree hn hm hf isolation
  obtain ⟨r,hr,le,lt⟩ := hw.2.2.2.2
  refine ⟨deg,n,first,⟨w,r,hw,hw.1,hw.2.1,hw.2.2.1,hr,le,lt,he,?_⟩,
    length,fee,fun A e G L D => PaperRun.linear b A e G L _ D R l n⟩
  intro T ht
  rw [hr]
  exact (verifier _ _ _ _ ht).1

end SU8.Compiler
