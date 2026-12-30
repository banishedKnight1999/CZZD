import SU8.ExactProjection
import SU8.TheoremTwo

/-! Specialize the reduction to the symbolic projection. The cost
covers conversion, coefficient formulas and the ordered sign scan. -/
open Matrix SU8.Reply SU8.IsolationDisk SU8.Word SU8.PhysicalAudit
open SU8.PaperTests SU8.Encoding SU8.GridInterpolant SU8.Refinement
open SU8.ProxyProgram SU8.PolynomialProgram SU8.Compiler
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

def metered (A e G L p : ℕ) (R : Input) (l : List Disk) :=
  PaperInput.conversionCost A e L p + count program p R l A e G

def bound (A e G : ℕ) :=
  PaperInput.constant A e + coefficient program A e G (ProxyProgram.precision program) *
    1792 * (Nat.log 2 1792 + 2)^(e+1)

variable {p : ℕ} {R : Input} {U : Proxy.M 7}
variable {l : List Disk} {u : Disk → ℂ}

theorem cost (A e G L p : ℕ) (R : Input) (l : List Disk)
    (hl : (centres l).length ≤ 294) :
    metered A e G L p R l ≤ BitCost.fast (bound A e G) (e+1) (L+p+1) :=
  combine_cost (by decide : 1 ≤ 1792) (proxy_width p)
    (uniform_cost program A e G (ProxyProgram.precision program) (v:=32*p+1792) (by omega) (vector p R) _ hl)
    ((PaperInput.charge A e L p).trans (increase _ _ _))

theorem linear (A e G L p D : ℕ) (R : Input) (l : List Disk)
    (hl : (centres l).length ≤ 294) (hL : L ≤ D*p) :
    metered A e G L p R l ≤ BitCost.fast
      (bound A e G*(D+1)*(Nat.log 2 (D+1)+2)^(e+1)) (e+1) (p+1) :=
  (cost A e G L p R l hl).trans (linear_input hL)

attribute [local irreducible] program source
open SU8.Budget in
theorem reduction (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1)
    (R : Input) (U : Proxy.M 7) (hu : Uᴴ * U = 1) (hd : U.det = 1)
    (hin : ‖asMatrix R - U‖ ≤ 1/2^(Encoding.precision ε+37))
    (hm : (source (Encoding.precision ε) R).branches)
    (hf : Frames (ProxyProgram.V (Encoding.precision ε) R)
      (equations (ProxyProgram.vector (Encoding.precision ε) R)) (source (Encoding.precision ε) R))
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
  obtain ⟨hp,he,_⟩ := precision_bounds h₀ h₁
  obtain ⟨hs,ht,hc⟩ := ready unit hin
  have deg := PolynomialProgram.degree hs hm
  obtain ⟨n,first,⟨_,w,_,_,hw⟩,length⟩ :=
    ProxyProgram.reading hp unit hin hs hm ht hc hf isolation
  obtain ⟨r,hr,le,lt⟩ := hw.2.2.2.2
  refine ⟨deg,n,first,⟨w,r,hw,hw.1,hw.2.1,hw.2.2.1,hr,le,lt,he,?_⟩,
    length,(fun A e G L => cost A e G L _ R l n),fun A e G L D => linear A e G L _ D R l n⟩
  intro T ht
  rw [hr]
  exact (verifier _ _ _ _ ht).1

end SU8.ExactTables
