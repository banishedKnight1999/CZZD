import SU8.SixthProduct

/-! Calculation of the three output layers from the pair block. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers (cov cov_mul uncov)
open SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.FinalSectors
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.Sectors SU8.LeftBorder SU8.RightPlane SU8.RightTilt
variable {U V W X Y F₀ F₁ : Single} {p q t r k u v : Circle}
structure Tail.Computed (g : Samples → Tail) : Prop where
  F : Ok live (fun d => (g d).F)
  U : Ok live (fun d => (g d).U)
  V : Ok live (fun d => (g d).V)
  W : Ok live (fun d => (g d).W)
  X₀ : Ok live (fun d => (g d).X₀)
  X₁ : Ok live (fun d => (g d).X₁)
  u : Ok live (fun d => (g d).u)
  v : Ok live (fun d => (g d).v)
  w : Ok live (fun d => (g d).w)
  a : Ok live (fun d => (g d).a)
  b : Ok live (fun d => (g d).b)
  c : Ok live (fun d => (g d).c)
  d : Ok live (fun d => (g d).d)
  h : Ok live (fun d => (g d).h)
  k : Ok live (fun d => (g d).k)
  f : Ok live (fun d => (g d).f)

open SU8.ControlledBasis
variable {g : Samples → LastTwo} {m o r n : Samples → Circle}
    {H : Samples → Single} {D : Samples → Pair}

theorem splice_cost (l : LastTwo.Computed g) (a : Ok live H) (p : Ok live m) (q : Ok live o)
    (s : Ok live r) (z : Ok live n) :
    Tail.Computed (fun d => splice (g d) (H d) (m d) (o d) (r d) (n d)) :=
  ⟨l.F,l.U,l.V,l.W.mul (a.adj.mul quarter_cost.rotZ.adj),fx_cost.adj,p.rotY.frame.adj,
    l.u,l.v,l.w,l.a,l.b,l.c,s.flipC,l.h,z.flipC,q.flipC⟩

theorem tail_cost (h : Ok live D) (e : Ok live m) :
    Tail.Computed (fun d => tailOf (D d) (m d)) := by
  have l := assembled_cost h
  exact splice_cost (lastTwo_cost (absolute_cost h) e (k7_cost h)
    (part_cost l 0 0) (part_cost l 1 1)) (adjust_cost h) (m6Angle_cost h)
    (omega_cost (initial_cost h)) (r6_cost h) (n7_cost h)

end SU8.FinalSectors
