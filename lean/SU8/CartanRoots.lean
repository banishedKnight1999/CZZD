import SU8.BellFactor

/-! Solve the three phase equations together. A tuple is
admissible precisely when its squares and its product agree with
the diagonal entries. -/
open Matrix SU8.Fiber SU8.Marker SU8.SignTable SU8.CompilerRun
open scoped ComplexConjugate
noncomputable section
namespace SU8.CompiledCartan
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

open SU8.OrderedBasis SU8.Cartan SU8.Word SU8.Reconstruct SU8.Circuit
open scoped Kronecker
variable {W : M4} {d : Vec}
abbrev Triple := Fin 3 → Circle
def display (z : Triple) := signs (z 0) (z 1) (z 2)

def Linked (d : Vec) (z : Triple) :=
  (∀ j : Fin 3, (z j).val^2 = conj (d 0 * d j.succ)) ∧
    (z 0).val*(z 1).val*(z 2).val = conj (d 0)

theorem display_linked (z : Triple) : Linked (display z) z := by
  let a := (z 0).val
  let b := (z 1).val
  let c := (z 2).val
  have t (x y w : Circle) :
      x.val^2 = conj ((conj x.val * conj y.val * conj w.val) *
        (conj x.val * y.val * w.val)) := by
    simp only [map_mul,starRingEnd_self_apply]
    linear_combination -x.val^2 * (conj w.val*w.val) * conj_unit y - x.val^2 * conj_unit w
  constructor
  · intro j
    fin_cases j
    · exact t (z 0) (z 1) (z 2)
    · change b^2 = conj (conj a * conj b * conj c * (a*conj b*c))
      rw [mul_comm (conj a) (conj b),mul_comm a (conj b)]
      exact t (z 1) (z 0) (z 2)
    change c^2 = conj (conj a * conj b * conj c * (a*b*conj c))
    rw [show conj a * conj b * conj c = conj c * conj a * conj b by ring,
      show a*b*conj c = conj c*a*b by ring]
    exact t (z 2) (z 0) (z 1)
  change a*b*c = conj (conj a * conj b * conj c)
  rw [map_mul,map_mul,starRingEnd_self_apply,starRingEnd_self_apply,starRingEnd_self_apply]

theorem display_eq {z : Triple} (h : Special (diagonal d)) :
    Linked d z ↔ d = display z := by
  refine ⟨fun e => ?_,fun u => u.symm ▸ display_linked z⟩
  have a := display_linked z
  have u : d 0 = display z 0 := (starRingEnd ℂ).injective (e.2.symm.trans a.2)
  have t : d 0 ≠ 0 := norm_ne_zero_iff.mp (((diag_un _).mp h.1 0).trans_ne one_ne_zero)
  have g (j : Fin 3) : d j.succ = display z j.succ := by
    have b := (e.1 j).symm.trans (a.1 j)
    rw [← u] at b
    exact mul_left_cancel₀ t ((starRingEnd ℂ).injective b)
  exact funext fun i => Fin.cases u g i

theorem linked_finite (d : Vec) : {z | Linked d z}.Finite :=
  (Set.Finite.pi' (fun j : Fin 3 => finite_power 2 (by decide) (conj (d 0 * d j.succ)))).subset
    fun _ h => h.1

theorem linked_exists (h : Special (diagonal d)) : ∃ z, Linked d z := by
  obtain ⟨x,y,z,e⟩ := signed_circles d h.1 h.2
  exact ⟨![x,y,z],(display_eq h).mpr e⟩

end SU8.CompiledCartan
