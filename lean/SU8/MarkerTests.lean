import SU8.MarkerChoice

/-! Signed Bell coincidences use complex equality. Exact tests
therefore distinguish all branches, including simultaneous ties. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan SU8.Reconstruct SU8.CenterBridge
open SU8.RightLayers SU8.CompilerRun SU8.Circuit SU8.AxisPlane
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SharedGate
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

open SU8.SignTable
open SU8.PauliVector SU8.FrameChoice
open scoped Classical
variable {D₀ : Type} {F : Domain D₀}
open SU8.GateRun SU8.SymPair SU8.Marker
variable {r : Rv} {m : Fin 4 → ℂ} {x y z : Circle}
variable {a : D₀ → Rv} {t : D₀ → Fin 4 → ℂ}

theorem accepts_test (v : Ok F a) (d : Ok F t) (i : Fin 16) :
    Test F (fun j => accepts (a j) (t j) i) := by
  fin_cases i
  · exact (v.entry 2).real.eq (Reg.zero F)
  · exact (v.entry 3).real.eq (Reg.zero F)
  · exact (v.entry 0).real.eq (Reg.zero F)
  · exact (v.entry 1).real.eq (Reg.zero F)
  · exact (d.entry 2).eq (d.entry 1)
  · exact (d.entry 2).eq (d.entry 1).neg
  · exact (d.entry 3).eq (d.entry 0)
  · exact (d.entry 3).eq (d.entry 0).neg
  · exact (d.entry 3).eq (d.entry 1)
  · exact (d.entry 3).eq (d.entry 1).neg
  · exact (d.entry 2).eq (d.entry 0)
  · exact (d.entry 2).eq (d.entry 0).neg
  · exact (d.entry 3).eq (d.entry 2)
  · exact (d.entry 3).eq (d.entry 2).neg
  · exact (d.entry 1).eq (d.entry 0)
  exact (d.entry 1).eq (d.entry 0).neg

variable {b c e : D₀ → Circle}

theorem diagonal_cost (u : Ok F b) (v : Ok F c) (w : Ok F e) :
    Ok F (fun j => signs (b j) (c j) (e j)) := by
  apply Ok.array
  intro i; fin_cases i
  · exact (u.val.conj.mul v.val.conj).mul w.val.conj
  · exact (u.val.conj.mul v.val).mul w.val
  · exact (u.val.mul v.val.conj).mul w.val
  exact (u.val.mul v.val).mul w.val.conj

theorem select_test (r : Ok F a) (u : Ok F b) (v : Ok F c) (w : Ok F e)
    (h : ∀ j, Cases (a j) (b j) (c j) (e j)) (i : Fin 16) :
    Test F (fun j => select (a j) (b j) (c j) (e j) (h j) = i) := by
  have k := accepts_test r (diagonal_cost u v w)
  exact ((k i).and (Test.univ (w:=fun l j => accepts (a j) (signs (b j) (c j) (e j)) l → i ≤ l)
    fun l => (k l).imp (Test.const F _))).congr fun j => (select_eq (h j) i).symm

end SU8.SharedGate
