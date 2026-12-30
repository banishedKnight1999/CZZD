import SU8.CorrelationExtract

/-! The selected factorization preserves the norm and the
orthogonality to the local vector, including a zero interaction. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.ControlledBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.RealBasis SU8.Sectors SU8.RightPlane SU8.RightTilt SU8.LeftBorder
open SU8.OutputBoundary
variable {x y₀ z u v w : V 3} {A X Y W : Pair} {U V' : Single} {r m o : Circle}
theorem transverse_dot (s : SingleTerm W x u v) :
    aVec W ⬝ᵥ cVec W = 0 := by
  rw [a_eq s,c_eq s,dotProduct_smul,s.orth,smul_zero]

theorem same_norm (s : SingleTerm W x u v) : cVec W ⬝ᵥ cVec W = u ⬝ᵥ u := by
  have h := computed_shape s
  rw [a_eq s] at h
  have e := add_left_cancel (s.eq.symm.trans h)
  have a := tensor_dot u v u v
  rw [e,tensor_dot,s.right,d_unit] at a
  simpa using a

theorem recover (s : SingleTerm W x u v) : SingleTerm W (aVec W) (cVec W) (dVec W) where
  eq := computed_shape s
  orth := transverse_dot s
  norm := by rw [same_norm s,a_eq s,s.norm]
  right := d_unit _

theorem cut_cost {Q : D₀ → Pair} (a : Ok F Q) (i : B) :
    Ok F (fun d => cut (Q d) i) := a.submatrix (fun j => (j,i)) (fun j => (j,i))

theorem oneBody_cost {Q : D₀ → Pair} (a : Ok F Q) :
    Ok F (fun d => oneBody (Q d)) :=
  ((cut_cost a 0).add (cut_cost a 1)).scale (Ok.int F ℂ 2).cinv

theorem rest_cost {Q : D₀ → Pair} (a : Ok F Q) :
    Ok F (fun d => rest (Q d)) :=
  (a.sub ((oneBody_cost a).kron (Ok.one F Single))).submatrix Prod.swap Prod.swap

theorem aVec_cost {Q : D₀ → Pair} (a : Ok F Q) : Ok F (fun d => aVec (Q d)) :=
  vec_cost (oneBody_cost a)

theorem cVec_cost {Q : Samples → Pair} (a : Ok live Q) : Ok live (fun d => cVec (Q d)) :=
  columnDir_cost (rest_cost a)

theorem dVec_cost {Q : Samples → Pair} (a : Ok live Q) : Ok live (fun d => dVec (Q d)) :=
  rowDir_cost (rest_cost a)

end SU8.ControlledBasis
