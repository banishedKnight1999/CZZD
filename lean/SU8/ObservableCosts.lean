import SU8.SeventhAxis
import SU8.ObservableBalance

/-! Register bounds for the two local angles, the cancellation
of the second one-body term, and the change of spectator basis. -/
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
variable {a : Samples → Pair} {t : Samples → Circle} {q : Samples → V 3}

theorem fx_cost : Ok live (fun _ => fx) := by
  have s := ((live_sqrt (Reg.two live)).div (Reg.two live)).cx
  exact s.spin (s.mul (Ok.I live))

theorem ZI_cost (F : Domain D₀) : Ok F (fun _ => ZI) :=
  (Ok.pauliZ F).kron (Ok.one F Single)

theorem sy_cost (h : Ok live t) : Ok live (fun d => sy (t d)) :=
  ((fx_cost.kron (Ok.one live Single)).mul (GateRun.zz_cost h)).mul
    (fx_cost.adj.kron (Ok.one live Single))

theorem part_cost {W : D₀ → Pair} (h : Ok F W) (i j : B) :
    Ok F (fun d => part (W d) i j) := h.submatrix (Prod.mk i) (Prod.mk j)

theorem localB_cost (h : Ok live a) : Ok live (fun d => localB (a d)) :=
  ((part_cost h 0 0).add (part_cost h 1 1)).scale (Ok.int live ℂ 2).cinv

theorem sixth_cost (h : Ok live a) : Ok live (fun d => sixth (a d)) :=
  pitch_cost (Ok.oneC live) (mat_cost
    (normal_cost (OutputBoundary.axis_cost live 1) (vec_cost (localB_cost h))))

theorem view_cost (h : Ok live a) : Ok live (fun d => view (a d)) := by
  have f := (Ok.one live Single).kron (sixth_cost h).rotY.frame
  exact (f.adj.mul h).mul f

theorem omega_cost (h : Ok live a) : Ok live (fun d => omega (a d)) :=
  balance_cost ((part_cost (view_cost h) 0 0).cell 0 1) ((part_cost (view_cost h) 1 1).cell 0 1)

theorem reduced_cost (h : Ok live a) : Ok live (fun d => reduced (a d)) := by
  have z := GateRun.zz_cost (omega_cost h)
  exact (z.adj.mul (view_cost h)).mul z

theorem body_cost (f : Ok live t) (g : Ok live q) :
    Ok live (fun d => body (t d) (q d)) := f.rotY.frame.cov (mat_cost g)

theorem rho_cost (f : Ok live t) (g : Ok live q) : Ok live (fun d => rho (t d) (q d)) := by
  have p := vec_cost (body_cost f g)
  exact GateRun.double_cost (p.entry 1).real (p.entry 0).real

theorem seventh_cost (f : Ok live t) (g : Ok live q) :
    Ok live (fun d => seventh (t d) (q d)) :=
  pitch_cost (Ok.oneC live) ((rho_cost f g).rotZ.cov (body_cost f g))

end SU8.ControlledBasis
