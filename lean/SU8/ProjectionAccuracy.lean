import SU8.ProjectionDisks

/-! Accuracy and code length for the first compatible real root
of the interpolant, using the reference isolating disks. -/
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
theorem accuracy (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1)
    (R : Input) (U : Proxy.M 7) (hu : Uᴴ * U = 1) (hd : U.det = 1)
    (hin : ‖asMatrix R - U‖ ≤ 1/2^(Encoding.precision ε+37)) :
    let p := Encoding.precision ε
    let s := source p R
    let l := disks p R
    Complete (equation s) l (label (equation s)) ∧ l.length ≤ 294 ∧
    (equation s).natDegree = 294 ∧ (centres l).length ≤ 294 ∧
    (∃ z t, ProxyProgram.selected program p R l = some t ∧ Accurate t z ∧
      First (ProxyProgram.V p R) s z ∧ 0 < parameter z ∧ chart (parameter z) = z) ∧
    (∃ (w : Code p) (r : ℚ), Certifies p (asMatrix R) U w ∧
      (∃ x : Domain, matrix8 x = output w) ∧ output w ∈ SU (Fin 8) ∧ QMat (output w) ∧
      (r:ℝ) = Encoding.bound p (asMatrix R) (output w) ∧
      ‖output w - U‖ ≤ (r:ℝ) ∧ (r:ℝ) < eta p ∧ eta p ≤ ε ∧
      ∀ T : Mat8, ‖asMatrix R-T‖ ≤ 1/2^(p+37) → ‖output w-T‖ ≤ (r:ℝ)) ∧
    bits p = 63*p+569+2*Nat.log 2 (p+1) := by
  have unit : FixedProxy.certified U := ⟨hu,hd⟩
  have d := complete unit hin
  obtain ⟨e,m,a,w,b,_⟩ := from_disks ε h₀ h₁ R U hu hd hin _ _ d
  exact ⟨d,count_disks unit hin,e,m,a,w,b⟩

end SU8.ExactTables
