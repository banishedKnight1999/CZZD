import SU8.BellSigns

/-! The orthogonal factors retain determinant one. If the
Bell transform is symmetric their product around the diagonal is
a real orthogonal congruence. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.CompiledCartan
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open SU8.OrderedBasis SU8.Cartan SU8.Word SU8.Reconstruct SU8.Circuit
open scoped Kronecker
variable {W : M4} {d : Vec}
def phaseMatrix (W : M4) (h : Special W) := diagonal (phases W h)
def leftO (W : M4) (h : Special W) := W * basisO W h * (phaseMatrix W h)ᴴ
def rightO (W : M4) (h : Special W) := (basisO W h)ᵀ

theorem right_rot (h : Special W) : Rotation4 (rightO W h) := by
  have e := basis_rot h
  refine ⟨trans_un e.un,?_,?_⟩
  · rw [rightO,← e.real,conjTranspose_conjTranspose,e.real,transpose_transpose]
  rw [rightO,det_transpose,e.det]

theorem phase_special (h : Special W) : Special (phaseMatrix W h) := (phases_ok h).1

theorem symmetric_eq (h : Special W) (e : Wᵀ = W) :
    W * basisO W h = basisO W h * phaseMatrix W h := by
  have t : problem W * basisO W h = basisO W h * diagonal (spectrum W h) :=
    (solved_ok (symmetric_problem h)).1.2.2.2
  rw [phaseMatrix,(phases_ok h).2.1 e,← t,problem,if_pos e]

theorem symmetric_left (h : Special W) (e : Wᵀ = W) : leftO W h = basisO W h := by
  rw [leftO,symmetric_eq h e,Matrix.mul_assoc,(phase_special h).1.right,Matrix.mul_one]

theorem gram (h : Special W) :
    (W*basisO W h)ᵀ * (W*basisO W h) = phaseMatrix W h * phaseMatrix W h := by
  by_cases e : Wᵀ=W
  · rw [symmetric_eq h e,transpose_mul,← (basis_rot h).real,Matrix.mul_assoc,
      ← Matrix.mul_assoc (basisO W h)ᴴ,show (basisO W h)ᴴ*basisO W h=1 from (basis_rot h).un,
      Matrix.one_mul,phaseMatrix,diagonal_transpose]
  rw [phaseMatrix,(phases_ok h).2.2 e,diagonalized,problem,if_neg e,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem left_rot (h : Special W) : Rotation4 (leftO W h) := by
  have u := basis_rot h
  have m := phase_special h
  have v := (h.1.mul u.un).mul m.1.adj
  have t : ((phaseMatrix W h)ᴴ)ᵀ = (phaseMatrix W h)ᴴ := by
    rw [phaseMatrix,diagonal_conjTranspose,diagonal_transpose]
  have r : (leftO W h)ᵀ * leftO W h = 1 := by
    rw [leftO,transpose_mul,t,Matrix.mul_assoc,← Matrix.mul_assoc (W*basisO W h)ᵀ,gram,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,show (phaseMatrix W h)ᴴ * phaseMatrix W h = 1
        from m.1,Matrix.one_mul,m.1.right]
  refine ⟨v,orthogonal_real v r,?_⟩
  rw [leftO,det_mul,det_mul,h.2,u.det,det_conjTranspose,m.2,star_one,one_mul,one_mul]

theorem bell_factor (h : Special W) : W = leftO W h * phaseMatrix W h * rightO W h := by
  rw [leftO,rightO,Matrix.mul_assoc (W*basisO W h),show (phaseMatrix W h)ᴴ * phaseMatrix W h =
    1 from (phase_special h).1,Matrix.mul_one,Matrix.mul_assoc,← (basis_rot h).real,
    (basis_rot h).un.right,Matrix.mul_one]

theorem leftO_cost {X : Samples → M4} (x : Ok live X) (h : ∀ d, Special (X d)) :
    Ok live (fun d => leftO (X d) (h d)) :=
  (x.mul (basisO_cost x h)).mul (phases_cost x h).diag.adj

theorem rightO_cost {X : Samples → M4} (x : Ok live X) (h : ∀ d, Special (X d)) :
    Ok live (fun d => rightO (X d) (h d)) :=
  (basisO_cost x h).transpose

end SU8.CompiledCartan
