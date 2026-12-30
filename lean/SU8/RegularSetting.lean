import SU8.LocalMetric
import SU8.CouplingMetric

/-! Test the original Cartan tuple first. A failing tuple is
replaced by the first admissible shift and the clamped unit quaternion. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
def rotor (v : Factors) := components (v.pa * v.la)
abbrev Setting := Col × Triple
def prepared (v : Factors) : Setting := (rotor v,v.z)
def Valid (p : Setting) := dot p.1 p.1 = 1
def Ready (p : Setting) := (∀ i, p.1 i ≠ 0) ∧ Regular p.2

def revised (δ : ℝ) (s : Scale δ) (p : Setting) : Setting :=
  (adjusted δ p.1,shifted δ s p.2)

open scoped Classical in
def regularize (δ : ℝ) (s : Scale δ) (p : Setting) :=
  if Ready p then p else revised δ s p

def realize (v : Factors) (p : Setting) :=
  ((v.paᴴ * quatW p.1) ⊗ₖ v.lb) * coupling p.2 * (v.pa ⊗ₖ v.pb)

theorem rotor_ok {v : Factors} (h : v.unit) :
    Valid (prepared v) ∧ v.pa * v.la = quatW (rotor v) :=
  components_ok (Sectors.su_mul h.2.2.1 h.1)

theorem realize_prepared {v : Factors} (h : v.unit) : realize v (prepared v) = v.value := by
  have a : v.paᴴ * quatW (rotor v) = v.la := by
    rw [← (rotor_ok h).2,← Matrix.mul_assoc,show v.paᴴ*v.pa=1 from Sectors.un_of_su h.2.2.1,
      Matrix.one_mul]
  simp only [realize,prepared,a,Factors.value]

theorem revised_ok (s : Scale δ) {p : Setting} (a : Valid p) :
    Valid (revised δ s p) ∧ Ready (revised δ s p) := by
  refine ⟨adjusted_unit s p.1,fun i => ?_,(chosen s p.2).regular s⟩
  exact abs_pos.mp ((by linarith [s.1] : 0 < δ/2).trans (adjusted_floor s a i))

theorem regularized (s : Scale δ) {p : Setting} (a : Valid p) :
    Valid (regularize δ s p) ∧ Ready (regularize δ s p) := by
  rw [regularize];split
  · exact ⟨a,by assumption⟩
  exact revised_ok s a

theorem row_unit {p : Setting} (a : Valid p) :
    dot (scalarRow p.1) (scalarRow p.1) = 1 := by
  simpa [dot,scalarRow,Fin.sum_univ_four] using (show dot p.1 p.1=1 from a)

theorem row_nonzero {p : Setting} (a : Ready p) : ∀ i, scalarRow p.1 i ≠ 0 := by
  intro i
  fin_cases i
  · exact a.1 0
  · exact neg_ne_zero.mpr (a.1 1)
  · exact neg_ne_zero.mpr (a.1 2)
  exact neg_ne_zero.mpr (a.1 3)

theorem family_eq (v : Factors) (p : Setting) :
    realize v p = family (scalarRow p.1) v.pa v.lb v.pb (p.2 0) (p.2 1) (p.2 2) := by
  rw [family,rowQ_inv];rfl

theorem realize_special {v : Factors} (h : v.unit) {p : Setting} (a : Valid p) :
    realize v p ∈ SU P := by
  rw [family_eq]
  exact family_su h.2.2.1 h.2.1 h.2.2.2 (row_unit a) _ _ _

theorem realize_good {v : Factors} (h : v.unit) {p : Setting} (a : Valid p) (b : Ready p) :
    good (realize v p) := by
  rw [family_eq]
  exact RightAlignment.regular h.2.2.1 h.2.1 h.2.2.2 (row_unit a) (row_nonzero b) _ _ _ b.2

end SU8.RegularShift
