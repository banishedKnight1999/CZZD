import SU8.SphereTouch

/-! A quaternion is linear in its four coordinates. Along a
unit sphere its derivative in the moving frame has trace zero. -/
open Matrix SU8.Fiber SU8.Word SU8.Reconstruct SU8.CenterBridge
open SU8.PhysicalAudit SU8.Budget SU8.Encoding
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rounding
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

variable {p d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
abbrev Four := Fin 4 → ℝ
def Q (x : Four) := spin (⟨x 0,x 3⟩:ℂ) (⟨x 2,x 1⟩:ℂ)

theorem Q_neg (x : Four) : Q (-x) = -Q x := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Q,spin,Complex.star_def]

theorem Q_norm (x : Four) :
    F (Q x) ^ 2 = 2 * ∑ i, x i ^ 2 := by
  rw [F_sq]
  simp [Q,spin,B,Fin.sum_univ_two,Fin.sum_univ_four,Complex.sq_norm,Complex.normSq_apply,
    Complex.star_def]
  ring

theorem Q_trace (x y : Four) :
    ((Q x)ᴴ * Q y).trace = ((2 * ∑ i, x i * y i : ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [trace,Matrix.mul_apply,Q,spin,B,Fin.sum_univ_two,Fin.sum_univ_four,Complex.star_def]
    <;> ring

theorem Q_unit {x : Four} (h : ∑ i, x i ^ 2 = 1) : Un (Q x) := by
  let s : Sphere 3 := ⟨x,h⟩
  exact frame_unit (fullEquiv.symm s)

theorem Q_der {a : ℝ → Four} {v : Four} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => a s i) (v i) t) (i j : B) :
    HasDerivAt (fun s => Q (a s) i j) (Q v i j) t := by
  fin_cases i <;> fin_cases j
  · exact complex_der (h 0) (h 3)
  · exact complex_der (h 2) (h 1)
  · exact (complex_der (h 2) (h 1).neg).neg
  exact complex_der (h 0) (h 3).neg

structure Lift (d : ℕ) where
  put : (Fin (d+1) → ℝ) → Four
  neg : ∀ x, put (-x) = -put x
  dot : ∀ x y, ∑ i, put x i * put y i = ∑ j, x j * y j
  der : ∀ {a : ℝ → Fin (d+1) → ℝ} {v : Fin (d+1) → ℝ} {t : ℝ},
    (∀ i, HasDerivAt (fun s => a s i) (v i) t) →
    ∀ j, HasDerivAt (fun s => put (a s) j) (put v j) t

theorem Lift.squares (l : Lift d) (x : Fin (d+1) → ℝ) :
    ∑ i, l.put x i ^ 2 = ∑ j, x j ^ 2 := by simpa only [sq] using l.dot x x

end SU8.Rounding
