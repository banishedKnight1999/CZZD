import SU8.JointCosts

/-! The matrix to diagonalize is the Bell transform itself
when symmetric and its transpose product otherwise. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.CompiledCartan
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open SU8.OrderedBasis SU8.Cartan SU8.Word SU8.Reconstruct SU8.Circuit
open scoped Kronecker
variable {W : M4} {d : Vec}
def Special (W : M4) := Un W ∧ W.det = 1

theorem bell_special {T : Pair} (h : T ∈ SU P) : Special (toBell T) :=
  ⟨bell_unit (Sectors.un_of_su h),(bell_det T).trans (mem_specialUnitaryGroup_iff.mp h).2⟩

open scoped Classical in
def problem (W : M4) := if Wᵀ=W then W else Wᵀ*W

theorem symmetric_problem (h : Special W) : RealSymmetricSolve (problem W) := by
  rw [problem]
  split
  · exact ⟨by assumption,h.1⟩
  exact ⟨by rw [transpose_mul,transpose_transpose],(trans_un h.1).mul h.1⟩

theorem determinant_problem (h : Special W) : (problem W).det = 1 := by
  simp [problem,apply_ite Matrix.det,det_mul,det_transpose,h.2]

theorem problem_cost {D : Type} {F : Domain D} {A : D → M4} (a : Ok F A) :
    Ok F (fun j => problem (A j)) :=
  Ok.branch (a.transpose.eq a) a (a.transpose.mul a)

def spectrum (W : M4) (h : Special W) := (solved (problem W) (symmetric_problem h)).1
def basisO (W : M4) (h : Special W) := (solved (problem W) (symmetric_problem h)).2

theorem basis_rot (h : Special W) : Rotation4 (basisO W h) :=
  (solved_ok (symmetric_problem h)).2

theorem diagonalized (h : Special W) :
    diagonal (spectrum W h) = (basisO W h)ᵀ * problem W * basisO W h := by
  have b : problem W * basisO W h = basisO W h * diagonal (spectrum W h) :=
    (solved_ok (symmetric_problem h)).1.2.2.2
  rw [Matrix.mul_assoc,b,← Matrix.mul_assoc,← (basis_rot h).real,
    show (basisO W h)ᴴ * basisO W h = 1 from (basis_rot h).un,Matrix.one_mul]

theorem spectrum_ok (h : Special W) : Special (diagonal (spectrum W h)) := by
  rw [diagonalized]
  have b := basis_rot h
  exact ⟨((trans_un b.un).mul (symmetric_problem h).2).mul b.un,by
    rw [det_mul,det_mul,det_transpose,b.det,determinant_problem h,one_mul,one_mul]⟩

variable {X : Samples → M4}
theorem spectrum_cost (x : Ok live X) (h : ∀ d, Special (X d)) :
    Ok live (fun d => spectrum (X d) (h d)) :=
  (solved_cost (problem_cost x) (fun d => symmetric_problem (h d))).fst

theorem basisO_cost (x : Ok live X) (h : ∀ d, Special (X d)) :
    Ok live (fun d => basisO (X d) (h d)) :=
  (solved_cost (problem_cost x) (fun d => symmetric_problem (h d))).snd

end SU8.CompiledCartan
