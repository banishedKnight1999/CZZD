import SU8.QuaternionClamp

/-! Read the quaternion of a local gate, clamp and renormalize
its four real coordinates, then convert it back. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
open Matrix SU8.Junction SU8.RightAlignment SU8.Cartan SU8.Word SU8.Fiber
open scoped Kronecker
variable {D : Type} {F : Domain D} {v : D → Col} {q x : D → ℝ}

theorem clamp_cost (a : Reg F q) (b : Reg F x) :
    Reg F (fun d => clamp (q d) (x d)) :=
  Reg.branch ((abs_cost b).lt a) (Reg.branch (b.lt (Reg.zero F)) a.neg a) b

theorem raised_cost (a : Reg F q) (b : Ok F v) : Ok F (fun d => raised (q d) (v d)) :=
  Ok.array fun j => (clamp_cost a (b.entry j).real).ok

theorem normalize_cost {w : Samples → Col} (a : Ok live w) :
    Ok live (fun d => normalize4 (w d)) :=
  Ok.array fun j => ((a.entry j).real.div (live_sqrt (RealBasis.dot_cost a a))).ok

theorem adjusted_cost {w : Samples → Col} {f : Samples → ℝ} (a : Reg live f) (b : Ok live w) :
    Ok live (fun d => adjusted (f d) (w d)) :=
  normalize_cost (raised_cost a b)

theorem quaternion_cost (a : Ok F v) : Ok F (fun d => quatW (v d)) :=
  QuaternionLift.quat_cost (a.entry 0).real (a.entry 1).real (a.entry 2).real (a.entry 3).real

theorem row_cost (a : Ok F v) : Ok F (fun d => scalarRow (v d)) := by
  apply Ok.array
  intro j
  fin_cases j
  · exact a.entry 0
  · exact (a.entry 1).neg
  · exact (a.entry 2).neg
  exact (a.entry 3).neg

def components (A : Single) : Col :=
  ![(A 0 0).re,(A 0 1).im,(A 0 1).re,(A 0 0).im]

theorem quaternion_data (v : Col) : components (quatW v) = v := by
  funext j
  fin_cases j <;> simp [components,quatW,quat,spin]

theorem components_ok {A : Single} (a : A ∈ SU B) :
    dot (components A) (components A) = 1 ∧ A = quatW (components A) := by
  obtain ⟨v,u,rfl⟩ := quatW_exists a
  rw [quaternion_data]
  exact ⟨u,rfl⟩

theorem components_cost {A : D → Single} (a : Ok F A) :
    Ok F (fun d => components (A d)) := by
  apply Ok.array
  intro j
  fin_cases j
  · exact (a.cell 0 0).re.ok
  · exact (a.cell 0 1).im.ok
  · exact (a.cell 0 1).re.ok
  exact (a.cell 0 0).im.ok

end SU8.RegularShift
