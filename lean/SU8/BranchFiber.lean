import SU8.BranchResultant
import SU8.ImplicitSeries
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Local expansion of a selected input line. Each polynomial
vanishing on that line contributes a factor of the corresponding
resultant. The derivative resultant singles out simple roots. -/
open Polynomial SU8.BranchSeries SU8.BranchResultant SU8.LocalSeries
noncomputable section
namespace SU8.BranchFiber
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

abbrev B := P[X]
def face (p : B) (z : ℂ) := p.map (evalRingHom z)
def value (p : B) (z a : ℂ) := eval a (face p z)
def curve (p : B) (z : ℂ) (w x : S) := eval x (p.map (along z w))

variable {b g : B} {z a : ℂ} {w x : S} {m : ℕ}

theorem face_map (p : B) (z : ℂ) (hw : at0 w = 0) :
    (p.map (along z w)).map at0 = face p z := by
  have e : at0.comp (along z w) = evalRingHom z :=
    RingHom.ext fun p => along_zero p z hw
  rw [map_map,e,face]

theorem start (p : B) (z : ℂ) (hw : at0 w = 0) :
    at0 (curve p z w x) = value p z (at0 x) := by
  rw [curve,residue_eval _ rfl,face_map p z hw,value]

theorem top (hb : b.natDegree ≤ 3) (hl : eval z (b.coeff 3) ≠ 0) :
    (face b z).natDegree = 3 := by
  apply le_antisymm (natDegree_map_le.trans hb)
  apply le_natDegree_of_ne_zero
  rw [coeff_map]
  exact hl

theorem choose_root (hb : b.natDegree ≤ 3) (hg : g.natDegree ≤ m)
    (hl : eval z (b.coeff 3) ≠ 0) (hv : eval z (proj 3 m b g) = 0) :
    ∃ a, value b z a = 0 ∧ value g z a = 0 := by
  change evalRingHom z (proj 3 m b g) = 0 at hv
  rw [proj_map] at hv
  exact BranchResultant.exists_root (by decide) (top hb hl) (natDegree_map_le.trans hg) hv

theorem avoid (hb : b.natDegree ≤ 3) (hg : g.natDegree ≤ m)
    (hv : eval z (proj 3 m b g) ≠ 0) (ha : value b z a = 0) :
    value g z a ≠ 0 := by
  intro h
  apply hv
  change evalRingHom z _ = 0
  rw [proj_map]
  exact zero_dvd_iff.mp (h ▸ evaluation_dvd (by decide : 0<3)
    (natDegree_map_le.trans hb) (natDegree_map_le.trans hg) ha : (0:ℂ) ∣ _)

theorem branch (hb : b.natDegree ≤ 3)
    (hj : eval z (proj 3 2 b (derivative b)) ≠ 0)
    (ha : value b z a = 0) (hw : at0 w = 0) :
    ∃ x, at0 x = a ∧ curve b z w x = 0 := by
  have hd : (derivative b).natDegree ≤ 2 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hb 1)
  apply implicit_root (b.map (along z w))
  · rw [face_map _ _ hw];exact ha
  · rw [face_map _ _ hw,face,derivative_map]
    exact avoid hb hd hj ha

theorem contribution (hb : b.natDegree ≤ 3) (hg : g.natDegree ≤ m)
    (hc : curve b z w x = 0) :
    curve g z w x ∣ along z w (proj 3 m b g) := by
  rw [proj_map]
  exact evaluation_dvd (by decide : 0<3) (natDegree_map_le.trans hb) (natDegree_map_le.trans hg) hc

end SU8.BranchFiber
