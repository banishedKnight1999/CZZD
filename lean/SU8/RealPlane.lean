import SU8.PlaneResidue
import SU8.Plane
import SU8.ChartRaw

/-! The real transfer plane and its projective line. The common
positive factor of the Gaussian numerators is retained in the plane
vectors and in the moment equation. -/
open Matrix SU8.SpinChart SU8.PolarPolynomial SU8.ExactTables SU8.ComplexTables
open SU8.TransferK SU8.Plane SU8.RotatedBlocks
open scoped ComplexConjugate
noncomputable section
namespace SU8.RealPlane
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

def X (v : ExactTables.Vector) : Plane.V := fun j => (tx (baseSignals v) j).re
def Z (v : ExactTables.Vector) : Plane.V := fun j => (tz (baseSignals v) j).re
def vec (x : Plane.V) : Vec ℂ := fun j => x j
def line (v : ExactTables.Vector) := Plane.line (X v) (Z v)
def directionAt (v : ExactTables.Vector) (t a b : ℝ) :=
  a • e (X v) (Z v) + b • Plane.h (X v) (Z v) t

variable {v : ExactTables.Vector} {U : Proxy.M 7} {D : ℝ}

theorem reX (v : ExactTables.Vector) : vec (X v) = tx (baseSignals v) := by
  have h := tx_map (starRingEnd ℂ) (baseSignals v)
  rw [reflect_signals,tx_flip] at h
  exact funext fun i => Complex.conj_eq_iff_re.mp (congrFun h i)

theorem reZ (v : ExactTables.Vector) : vec (Z v) = tz (baseSignals v) := by
  have h := tz_map (starRingEnd ℂ) (baseSignals v)
  rw [reflect_signals,tz_flip] at h
  exact funext fun i => Complex.conj_eq_iff_re.mp (congrFun h i)

theorem transverse (h : Line v) : delta (X v) (Z v) ≠ 0 := by
  intro he
  apply PlaneResidue.trans h
  rw [PlaneResidue.delta,← reX,← reZ]
  unfold vec
  exact_mod_cast he

theorem vec_direction (v : ExactTables.Vector) {t : ℝ} (ht : t ≠ 0) (a : ℝ) :
    vec (line v t (some a)) = axis (baseSignals v) (Compiler.chart t) ((t*a:ℝ):ℂ) := by
  rw [axis,← reX,← reZ]
  have e : vec (line v t (some a)) =
      direction (vec (X v)) (vec (Z v)) (Compiler.chart t) ((t*a:ℝ):ℂ) := by
    rw [← show Complex.ofRealHom ∘ X v = vec (X v) from rfl,
      ← show Complex.ofRealHom ∘ Z v = vec (Z v) from rfl]
    have r : line v t (some a) = direction (X v) (Z v) (Compiler.chart t) (t*a) := by
      funext i
      fin_cases i <;> simp [line,Plane.line,Graded.pencil,Plane.e,Plane.h,tau,
        direction,pole,tangent,Compiler.chart] <;> field_simp <;> ring
    rw [r];exact direction_map Complex.ofRealHom _ _ _ _
  exact e

theorem signal (hn : Normal v U D) (x : Plane.V) :
    SpinChart.join (combine (baseSignals v) (vec x)) =
      (D:ℂ)^2 • ChartRaw.obsMap (blocks U) x := by
  rw [baseSignals,combine_obs,join_obs,hn.blocks_pos,hn.blocks_neg,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,← sq]
  have e : tilt Complex.I (vec x) =
      Rotation.localGate (x 2) (conj ((x 0:ℂ) + x 1*Complex.I))
        ((x 0:ℂ) + x 1*Complex.I) (-(x 2:ℂ)) := by
    rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,← sub_eq_add_neg];rfl
  rw [e];rfl

end SU8.RealPlane
