import SU8.ExactFrames

/-! Ordered selection from isolating disks and refinement streams
for the projection of the rounded input. -/
open Matrix SU8.Reply SU8.IsolationDisk SU8.Word SU8.PhysicalAudit
open SU8.PaperTests SU8.Encoding SU8.GridInterpolant SU8.Refinement
open SU8.ProxyProgram SU8.PolynomialProgram SU8.Compiler
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

attribute [local irreducible] program source
open SU8.Budget in
theorem from_disks (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1)
    (R : Input) (U : Proxy.M 7) (hu : Uᴴ * U = 1) (hd : U.det = 1)
    (hin : ‖asMatrix R - U‖ ≤ 1/2^(Encoding.precision ε+37))
    (l : List Disk) (u : Disk → ℂ)
    (isolation : Complete (equation (source (Encoding.precision ε) R)) l u) :
    let p := Encoding.precision ε
    let s := source p R
    (equation s).natDegree = 294 ∧ (centres l).length ≤ 294 ∧
    (∃ z t, ProxyProgram.selected program p R l = some t ∧ Accurate t z ∧
      First (ProxyProgram.V p R) s z ∧ 0 < parameter z ∧ chart (parameter z) = z) ∧
    (∃ (w : Code p) (r : ℚ), Certifies p (asMatrix R) U w ∧
      (∃ x : Domain, matrix8 x = output w) ∧ output w ∈ SU (Fin 8) ∧ QMat (output w) ∧
      (r:ℝ) = Encoding.bound p (asMatrix R) (output w) ∧
      ‖output w - U‖ ≤ (r:ℝ) ∧ (r:ℝ) < eta p ∧ eta p ≤ ε ∧
      ∀ T : Mat8, ‖asMatrix R-T‖ ≤ 1/2^(p+37) → ‖output w-T‖ ≤ (r:ℝ)) ∧
    bits p = 63*p+569+2*Nat.log 2 (p+1) ∧
    (∀ A e G L, metered A e G L p R l ≤
      BitCost.fast (ExactTables.bound A e G) (e+1) (L+p+1)) ∧
    (∀ A e G L D, L ≤ D*p → metered A e G L p R l ≤
      BitCost.fast (ExactTables.bound A e G*(D+1)*(Nat.log 2 (D+1)+2)^(e+1)) (e+1) (p+1)) := by
  have unit : FixedProxy.certified U := ⟨hu,hd⟩
  exact reduction ε h₀ h₁ R U hu hd hin (branches unit hin) (frames unit hin) l u isolation

end SU8.ExactTables
