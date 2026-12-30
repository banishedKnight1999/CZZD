import SU8.ObservableAxis
import SU8.ScalarBalance

/-! In the selected basis the local term has zero diagonal.
The sixth-layer coupling cancels its remaining two entries. -/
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
def view (X : Pair) := ((1:Single) ⊗ₖ y (sixth X))ᴴ * X * ((1:Single) ⊗ₖ y (sixth X))
def omega (X : Pair) := balanceAt (part (view X) 0 0 0 1) (part (view X) 1 1 0 1)
def reduced (X : Pair) := (zz2 (omega X))ᴴ * view X * zz2 (omega X)

theorem view_ok (h : Reflect X) : Reflect (view X) :=
  h.move (tensor_unit one_unit (uu (y_su _)))

theorem reduced_ok (h : Reflect X) : Reflect (reduced X) := (view_ok h).move (zz2_unit _)

theorem view_diag (h : Reflect X) :
    part (view X) 1 1 0 0 = -part (view X) 0 0 0 0 ∧
    part (view X) 1 1 1 1 = -part (view X) 0 0 1 1 := by
  have e : sumDiag (view X) = cov (y (sixth X)) (sumDiag X) := by
    rw [sumDiag,view,part_rotate,part_rotate,cov,sumDiag,Matrix.mul_add,Matrix.add_mul]
  have r : trace (pauliZ * sumDiag (view X)) = 0 := by
    rw [e,trace_mul_comm]
    have b := b_orthogonal h
    have u := uu (y_su (sixth X))
    rw [y6] at b
    have g := orth_cov u (sumDiag X) (y (sixth X) * pauliZ * (y (sixth X))ᴴ)
    have t : cov (y (sixth X)) (y (sixth X) * pauliZ * (y (sixth X))ᴴ) = pauliZ := by
      rw [cov,← Matrix.mul_assoc,← Matrix.mul_assoc,show _ᴴ * _=1 from u,Matrix.one_mul,
        Matrix.mul_assoc,show _ᴴ * _=1 from u,Matrix.mul_one]
    rw [t,b] at g
    exact g
  have s := (sum_vec (view_ok h)).2
  rw [(RightAlignment.entries _).1] at s
  rw [(RightAlignment.entries _).2] at r
  simp only [sumDiag,Matrix.add_apply] at r s
  constructor
  · linear_combination (s+r)/2
  · linear_combination (s-r)/2

theorem inverse_diagonal {A C : Single} (ha : Aᴴ=A) (hc : Cᴴ=C)
    (ht : (A*A).trace=(C*C).trace)
    (h₀ : C 0 0 = -A 0 0) (h₁ : C 1 1 = -A 1 1) :
    let z := balanceAt (A 0 1) (C 0 1)
    rotZ z * C * (rotZ z)ᴴ = -((rotZ z)ᴴ * A * rotZ z) := by
  have ho := balance_ok (equal_cross ha hc ht h₀ h₁)
  dsimp only at ho ⊢
  have ho' := congrArg (starRingEnd ℂ) ho
  simp only [map_mul,map_neg,starRingEnd_self_apply,
    show conj (A 0 1) = A 1 0 from congrArg (fun T : Single => T 1 0) ha,
    show conj (C 0 1) = C 1 0 from congrArg (fun T : Single => T 1 0) hc] at ho'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z_adjoint,rotZ,Reconstruct.flip,pick,mul_diagonal,diagonal_mul,Complex.star_def,h₀,h₁]
  · ring
  · linear_combination ho
  · linear_combination ho'
  · ring

theorem no_local (h : Reflect X) : part (reduced X) 1 1 = -part (reduced X) 0 0 := by
  have a := view_ok h
  obtain ⟨p,q⟩ := view_diag h
  have e := inverse_diagonal (a.hpart 0 0) (a.hpart 1 1) a.same_trace p q
  simpa [reduced,omega,Sectors.blk_zz,part_conj] using e

end SU8.ControlledBasis
