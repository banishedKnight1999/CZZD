import SU8.IntegerSigns
import SU8.GridProxy
import SU8.FrameCertificate

/-! Finite rational replies to Algorithm 1. The numerator and
denominator below are given by the integer formulas, including the
row order, the determinant correction and the chosen grid. -/
open Matrix SU8.Proxy SU8.Encoding SU8.FixedProxy SU8.PaperInput SU8.Compiler
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Reply
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

abbrev Input := Mat (ℚ × ℚ) 7

def asMatrix (R : Input) : M 7 := Matrix.of fun i j => ⟨(R i j).1,(R i j).2⟩

def saved (p : ℕ) (R : Input) : Mat G 7 := Matrix.of fun i j =>
  ⟨read p (R i j).1,read p (R i j).2⟩

def adjust (p : ℕ) (a : F) (u : ℤ) := residue ((2:F)^(p+54)*a).val (1024*u)
def L (p : ℕ) (D : Mat G 7) : Mat G 7 := Matrix.of fun i j =>
  ⟨adjust p ((X₀ i j + Y₀ i j)/2) (D i j).re,
   adjust p ((X₀ i j - Y₀ i j)/(2*469)) (D i j).im⟩

theorem grid_eq (p : ℕ) (R : Input) :
    L p (saved p R) = lattice p X₀ Y₀ (inputGrid p (asMatrix R)) := by
  ext i j : 1
  apply Zsqrtd.ext <;>
    simp only [lattice,L,saved,adjust,inputGrid,asMatrix,of_apply,read_eq,adjust_eq]

def signsOf (p : ℕ) (D : Mat G 7) := IntegerSigns.pick p (L p D)
def B (p : ℕ) (D : Mat G 7) :=
  (2:G)^(p+54) • (1:Mat G 7) + signs G (signsOf p D) * L p D
def num (p : ℕ) (D : Mat G 7) := numerG p (signsOf p D) (B p D)
def den (p : ℕ) (D : Mat G 7) := denomG p (B p D)

theorem signs_eq (p : ℕ) (R : Input) :
    signsOf p (saved p R) = GridProxy.sign p (asMatrix R) := by
  rw [signsOf,grid_eq,IntegerSigns.pick_eq];rfl

theorem B_eq (p : ℕ) (R : Input) :
    B p (saved p R) = GridProxy.B p (asMatrix R) := by
  rw [B,signs_eq,grid_eq];rfl

def proxy (p : ℕ) (D : Mat G 7) := ((den p D:ℂ)⁻¹) • emb.mapMatrix (num p D)

theorem certified_proxy {p : ℕ} {R : Input} {U : M 7}
    (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    let D := saved p R
    let V := proxy p D
    regulated p V U X₀ Y₀ (num p D) (den p D) ∧
    Nonempty (Twin V X₀ Y₀) ∧ Physical.Regular (TransferK.blocks V) := by
  obtain ⟨r,m,t⟩ := GridProxy.valid p (asMatrix R) U hu h
  have n : num p (saved p R) = GridProxy.N p (asMatrix R) := by
    rw [num,signs_eq,B_eq];rfl
  have d : den p (saved p R) = GridProxy.d p (asMatrix R) := by
    rw [den,B_eq];rfl
  have eq : proxy p (saved p R) = GridProxy.V p (asMatrix R) := by
    have e := r.2.2.2.2.1
    have nz : (GridProxy.d p (asMatrix R):ℂ) ≠ 0 := by exact_mod_cast r.2.2.1.ne'
    rw [proxy,n,d,e,inv_smul_smul₀ nz]
  dsimp only
  rw [eq,n,d]
  exact ⟨r,m,t⟩

theorem selected_frame {p : ℕ} (hp : 1 ≤ p) {R : Input} {U : M 7}
    (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    let V := proxy p (saved p R)
    ∃ t x, 0 ≤ t ∧ Fits V t x ∧ Rounded p (asMatrix R) U V := by
  obtain ⟨r,_,reg⟩ := certified_proxy hu h
  obtain ⟨t,x,ht,hb,hk⟩ := ParamLine.success (TransferK.unitary r.1.1) reg AxisTheorem.generators
  exact ⟨t,x,ht,⟨hb,hk⟩,finish hp h r.1 r.2.1 (t:=t) (x:=x) ⟨hb,hk⟩⟩

end SU8.Reply
