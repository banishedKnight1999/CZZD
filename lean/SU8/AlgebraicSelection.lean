import SU8.SelectedRoot
import SU8.RealChoices

/-! The selected coordinate is a real algebraic register. Its
semantic value is unique, and the only digits used to access it
are those of the first passing disk in the proved scan. -/
open SU8.BitNetwork SU8.Reply SU8.ProxyProgram
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1350000
set_option maxRecDepth 10000

open Polynomial SU8.PolynomialProgram SU8.GridInterpolant
open SU8.ExactTables
attribute [local irreducible] program source

open SU8.Compiler SU8.Refinement

def rootAt : Values problem8 := fun i x => (chosen_spec i x).choose
def frameAt : Values problem8 := fun i x => parameter (rootAt i x)

theorem firstAt (i : problem8.Shape) (x : problem8.In i) :
    First (ProxyProgram.V (prec i) (sourceIn i x)) (source (prec i) (sourceIn i x))
      (rootAt i x) := (chosen_spec i x).choose_spec.2.1

theorem firstUnique (i : problem8.Shape) (x : problem8.In i) {y : ℝ}
    (h : First (ProxyProgram.V (prec i) (sourceIn i x)) (source (prec i) (sourceIn i x)) y) :
    rootAt i x = y := by
  have e := firstAt i x
  exact le_antisymm (e.2.2 y h.1 h.2.1) (h.2.2 _ e.1 e.2.1)

theorem root_register : A problem8 rootAt := by
  constructor
  · apply projected_poly.root (fun i x => (projected_data i x).nonzero)
    intro i x
    obtain ⟨U,hu,h⟩ := x.property.2
    have a := agrees hu h
    have b := branches hu h
    exact (primitive_input hu h).roots _ ((in_queue a b _).mpr (firstAt i x).1)
  intro m g
  refine ⟨_,coordinate_cost g,fun i x => ?_⟩
  have t := (chosen_spec i x).choose_spec.1 (m i)
  rw [← coordinate_eq m] at t
  simpa only [Near,RootIsolation.tick,rootAt,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
    Rat.cast_ofNat] using t

theorem A.nat (S : Stage) (n : ℕ) : A S (fun _ _ => (n:ℝ)) :=
  (A.int S n).congr fun _ _ => by simp

theorem A.two (S : Stage) : A S (fun _ _ => 2) := by simpa using A.nat S 2

theorem frame_register : A problem8 frameAt := by
  have g : A problem8 (fun _ _ => 4) := by simpa using A.nat problem8 4
  exact (root_register.add ((root_register.pow 2).add g).sqrt).div (A.two problem8)

end SU8.Circuit
