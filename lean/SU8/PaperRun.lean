import SU8.ProxyProgram
import SU8.UniformOffsets
import SU8.InputCost

/-! Selection by isolating real roots. The projection identities and the disk
isolator interface are explicit. The charge covers conversion, the
coefficient formulas and the adaptive scan. -/
open SU8.ProxyProgram SU8.PolynomialProgram SU8.Reply SU8.SourceForms
open SU8.IsolationDisk SU8.Refinement SU8.Encoding SU8.PaperTests
open SU8.Compiler SU8.GridInterpolant
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.PaperRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

abbrev Template := Form (BitCost.Symbols Index)

def tables (b : Template) (p : ℕ) (R : Input) :=
  b.change (MvPolynomial.eval (vector p R))

def metered (b : Template) (A e G L p : ℕ) (R : Input) (l : List Disk) :=
  PaperInput.conversionCost A e L p + count (plan b) p R l A e G

def bound (b : Template) (A e G : ℕ) :=
  PaperInput.constant A e + coefficient (plan b) A e G (precision (plan b)) *
    1792 * (Nat.log 2 1792 + 2)^(e+1)

variable {b : Template} {p : ℕ} {R : Input} {U : Proxy.M 7}
variable {l : List Disk} {u : Disk → ℂ}

theorem cost (b : Template) (A e G L p : ℕ) (R : Input) (l : List Disk)
    (hl : (centres l).length ≤ 294) :
    metered b A e G L p R l ≤ BitCost.fast (bound b A e G) (e+1) (L+p+1) :=
  combine_cost (by decide : 1 ≤ 1792) (proxy_width p)
    (uniform_cost (plan b) A e G (precision (plan b)) (v:=32*p+1792) (by omega) (vector p R) _ hl)
    ((PaperInput.charge A e L p).trans (increase _ _ _))

theorem linear (b : Template) (A e G L p D : ℕ) (R : Input) (l : List Disk)
    (hl : (centres l).length ≤ 294) (hL : L ≤ D*p) :
    metered b A e G L p R l ≤ BitCost.fast
      (bound b A e G*(D+1)*(Nat.log 2 (D+1)+2)^(e+1)) (e+1) (p+1) :=
  (cost b A e G L p R l hl).trans (linear_input hL)

theorem theorem2_checked (hp : 1 ≤ p) (hu : FixedProxy.certified U)
    (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37))
    (hg : Degrees b) (hn : Nodes (tables b p R))
    (hm : (source (tables b p R)).branches)
    (hf : Frames (V p R) (IntegralResidual.real (tables b p R).t) (source (tables b p R)))
    (hd : Complete (equation (source (tables b p R))) l u) :
    (equation (source (tables b p R))).natDegree = 294 ∧
    (centres l).length ≤ 294 ∧
    (∃ z t, selected (plan b) p R l = some t ∧ Accurate t z ∧
      First (V p R) (source (tables b p R)) z ∧
      0 < parameter z ∧ chart (parameter z) = z) ∧
    Rounded p (asMatrix R) U (V p R) ∧ bits p = 63*p+569+2*Nat.log 2 p ∧
    ∀ A e G L, metered b A e G L p R l ≤ BitCost.fast (bound b A e G) (e+1) (L+p+1) := by
  have ho : Offsets (tables b p R) :=
    SourceForms.specialize hg (MvPolynomial.eval (vector p R))
  have hs := SourceForms.profile ho hn
  obtain ⟨len,res,out,siz⟩ :=
    reading hp hu h hs hm (samples b (vector p R)) (coherent ho hn) hf hd
  exact ⟨degree hs hm,len,res,out,siz,fun A e G L => cost b A e G L p R l len⟩

end SU8.PaperRun
