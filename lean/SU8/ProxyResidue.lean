import SU8.ProxyProgram
import SU8.SourceControl

/-! All possible Gaussian numerator residues lie on a single line
over the residue field. Its parameter is the common denominator. -/
open SU8.Proxy SU8.ProxyProgram SU8.Reply SU8.FixedProxy SU8.ReducedTransfer
open SU8.SourceForms
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ProxyResidue
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

def line (d : F) : Index → F
  | none => d
  | some (i,j,false) => d*((X₀ i j+Y₀ i j)/2)
  | some (i,j,true) => d*((X₀ i j-Y₀ i j)/(2*469))

theorem recover (a b x y d : F) (h : a+b*469=d*x) (k : a+b*(-469)=d*y) :
    a=d*((x+y)/2) ∧ b=d*((x-y)/(2*469)) := by
  have t : (2:F) ≠ 0 := by decide
  have s : (469:F) ≠ 0 := by decide
  constructor
  · rw [← mul_div_assoc,eq_div_iff t,mul_add,← h,← k];ring
  · rw [← mul_div_assoc,eq_div_iff (mul_ne_zero t s),mul_sub,← h,← k];ring

variable {p : ℕ} {R : Input} {U : M 7}

theorem on_line (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    ∃ d : F, d ≠ 0 ∧ modP ∘ vector p R = line d := by
  obtain ⟨r,_,_⟩ := certified_proxy hu h
  obtain ⟨hn,hx,hy⟩ := r.2.2.2.2.2.2
  let N := num p (saved p R)
  let d : F := den p (saved p R)
  have split (i j : Fin 8) :
      ((N i j).re : F) = d*((X₀ i j+Y₀ i j)/2) ∧
      ((N i j).im : F) = d*((X₀ i j-Y₀ i j)/(2*469)) :=
    recover _ _ _ _ _ (congrArg (fun M => M i j) hx) (congrArg (fun M => M i j) hy)
  refine ⟨d,hn,?_⟩
  funext a
  rcases a with _|⟨i,j,_|_⟩
  · rfl
  · exact (split i j).1
  · exact (split i j).2

def atResidue (d : F) : BitCost.Symbols Index →+* F :=
  MvPolynomial.eval₂Hom modP (line d)

theorem evaluation (hu : certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    ∃ d : F, d ≠ 0 ∧ modP.comp (MvPolynomial.eval (vector p R)) = atResidue d := by
  obtain ⟨d,ne,e⟩ := on_line hu h
  refine ⟨d,ne,?_⟩
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [atResidue]
  · intro i
    rw [RingHom.comp_apply,MvPolynomial.eval_X]
    exact (congrFun e i).trans (MvPolynomial.eval₂Hom_X' modP (line d) i).symm

end SU8.ProxyResidue
