import SU8.CartanRoots

/-! The least linked triple is determined by the ordered
joint spectrum, with no choice supplied to the compiler. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.CompiledCartan
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open SU8.OrderedBasis SU8.Cartan SU8.Word SU8.Reconstruct SU8.Circuit
open scoped Kronecker
variable {W : M4} {d : Vec}
def angleKey := tupleKey (Fin 3) phaseKey

theorem first_triple (h : Special (diagonal d)) :
    ∃ z, Earliest angleKey (Linked d) z :=
  earliest_exists angleKey (linked_finite d) (linked_exists h)

def angles (d : Vec) (h : Special (diagonal d)) := (first_triple h).choose

theorem angles_eq (h : Special (diagonal d)) : d = display (angles d h) :=
  (display_eq h).mp (first_triple h).choose_spec.1

theorem linked_test {J : Type} {F : Domain J} {x : J → Vec} (a : Ok F x) :
    Formula F (fun j => Linked (x j)) := by
  intro D G e z t v
  have b := a.pull t
  have f := b.entry 0
  exact (Test.univ (w:=fun i j => ((z j i).val)^2 =
    conj (x (e j) 0 * x (e j) (Fin.succ i))) fun i =>
      ((v.entry i).val.pow 2).eq (f.mul (b.entry i.succ)).conj).and
    ((((v.entry 0).val.mul (v.entry 1).val).mul (v.entry 2).val).eq f.conj)

theorem angles_cost {X : Samples → Vec} (x : Ok live X)
    (h : ∀ j, Special (diagonal (X j))) : Ok live (fun j => angles (X j) (h j)) :=
  (linked_test x).from_least (Key.phase.tuple (Fin 3)) (selectable problem8)
    (tupleKey_injective (Fin 3) phaseKey_injective) fun j => (first_triple (h j)).choose_spec

def coordinates (W : M4) (h : Special W) := angles (phases W h) (phase_special h)

def coupling (z : Triple) := central (z 0) (z 1) (z 2)

theorem coordinates_cost {X : Samples → M4} (x : Ok live X) (h : ∀ j, Special (X j)) :
    Ok live (fun j => coordinates (X j) (h j)) :=
  angles_cost (phases_cost x h) (fun j => phase_special (h j))

theorem restore_coupling (h : Special W) :
    toPair (phaseMatrix W h) = coupling (coordinates W h) := by
  have b : phases W h = display (coordinates W h) := angles_eq (phase_special h)
  rw [phaseMatrix,b]
  exact central_exact _ _ _

theorem computed_factor {T : Pair} (a : T ∈ SU P) :
    T = toPair (leftO (toBell T) (bell_special a)) *
      coupling (coordinates (toBell T) (bell_special a)) *
      toPair (rightO (toBell T) (bell_special a)) := by
  have s := congrArg toPair (bell_factor (bell_special a))
  rwa [pair_bell,pair_mul,pair_mul,restore_coupling] at s

end SU8.CompiledCartan
