import SU8.Reply
import SU8.SortRoots
import SU8.ProgramCost
import SU8.FrameProjection

/-! A single vector of Gaussian numerator coordinates and the positive
common denominator supplies the input to every symbolic polynomial. -/
open SU8.Reply SU8.PolynomialProgram SU8.BitCost SU8.IsolationDisk SU8.Refinement
open SU8.Compiler SU8.RootScan SU8.ReducedTransfer SU8.FixedProxy SU8.Encoding
open SU8.PaperTests SU8.GridInterpolant
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ProxyProgram
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000

abbrev Index := Option (Fin 8 × Fin 8 × Bool)
abbrev Plan := Program Index

def vector (p : ℕ) (R : Input) : Index → ℤ
  | none => den p (saved p R)
  | some (i,j,false) => (num p (saved p R) i j).re
  | some (i,j,true) => (num p (saved p R) i j).im

def width (p : ℕ) := 32*p+1792
def V (p : ℕ) (R : Input) := proxy p (saved p R)
def precision (b : Plan) := (calibrate 294 (k b)).choose

variable {p : ℕ} {R : Input} {U : Proxy.M 7}
variable {s : Source} {b : Plan} {c : ℝ} {l : List Disk} {u : Disk → ℂ}

theorem width_bound (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    ∀ i, |vector p R i| ≤ 2^(width p) := by
  obtain ⟨r,_,_⟩ := certified_proxy hu h
  have h₀ : 0 < den p (saved p R) := r.2.2.1
  have h₁ : den p (saved p R) ≤ 2^(width p) := by
    have t : (den p (saved p R):ℝ) < 2^(width p) := r.2.2.2.1
    exact_mod_cast t.le
  have a := r.2.2.2.2.2.1
  rintro (_|⟨i,j,_|_⟩)
  · rw [vector,abs_of_pos h₀];exact h₁
  · exact (a i j).1.trans h₁
  · exact (a i j).2.trans h₁

def selected (b : Plan) (p : ℕ) (R : Input) (l : List Disk) :=
  scan b (precision b) (width p) (vector p R) (centres l)

def count (b : Plan) (p : ℕ) (R : Input) (l : List Disk) (A e G : ℕ) :=
  steps b A e G (precision b) (width p) (vector p R) (centres l)

theorem preconditions (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37))
    (hs : Agrees s) (m : s.branches) (ht : At b s (vector p R)) :
    Inputs (data b (vector p R)) s (equation s) (signInput b (vector p R))
      (k b) (H b*width p) := by
  have e := inputs hs m ht (show 1 ≤ width p by unfold width;omega) (width_bound hu h)
  rw [(paired b ht).1] at e
  exact e

theorem reading (hp : 1 ≤ p) (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37))
    (hs : Agrees s) (m : s.branches) (ht : At b s (vector p R))
    (hc : Coherent (data b (vector p R)) s c) (hf : Frames (V p R) (data b (vector p R)) s)
    (hd : Complete (equation s) l u) :
    (centres l).length ≤ 294 ∧
    (∃ z t, selected b p R l = some t ∧ Accurate t z ∧ First (V p R) s z ∧
      0 < parameter z ∧ chart (parameter z) = z) ∧
    Rounded p (asMatrix R) U (V p R) ∧ bits p = 63*p+569+2*Nat.log 2 (p+1) := by
  obtain ⟨r,_,hr⟩ := certified_proxy hu h
  obtain ⟨_,_,z,hz,a,d,_,_,_,w⟩ := Compiler.ordered hp h r.1 r.2.1 hr hs m (projection hs hc hf)
  have hv : 1 ≤ H b*width p := Nat.mul_pos (Nat.succ_pos _) (by unfold width;omega)
  obtain ⟨length,t,f,g⟩ := RootScan.ordered hs m hc (fun y _ => hf.physical y) hz
    (preconditions hu h hs m ht) hv (calibrate 294 (k b)).choose_spec (links hs m hd)
  exact ⟨length,⟨z,t,f,g,hz,a,d⟩,w,bits_exact p⟩

end SU8.ProxyProgram
