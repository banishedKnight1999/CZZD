import SU8.DeterminantChoices

/-! The special-unitary blocks passed to the two Cartan
factorizations. The marker remains zero after removing the phases. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.Fiber SU8.CenterBridge SU8.Word SU8.Reconstruct SU8.Marker SU8.ExteriorPhase
open scoped Kronecker

def removePhase (X : M4) (a : Circle) := conj a.val • X

theorem remove_ok {X : M4} (h : Un X) (a : Circle) (e : a.val^4 = X.det) :
    pairGate (removePhase X a) ∈ SU P ∧ X = a.val • removePhase X a := by
  obtain ⟨Q,hq,hx⟩ := strip h a e
  have t : removePhase X a = Q := by rw [removePhase,hx,smul_smul,conj_unit,one_smul]
  rw [t]
  exact ⟨hq,hx⟩

theorem removed_cost {X : Samples → M4} {a : Samples → Circle}
    (h : Ok live X) (g : Ok live a) : Ok live (fun d => removePhase (X d) (a d)) :=
  h.scale g.val.conj

def Q0 (d : Samples) := removePhase (A0 d) (u0 d)
def Q1 (d : Samples) := removePhase (A1 d) (u1 d)
def Q2 (d : Samples) := removePhase (B0 d) (v0 d)
def Q3 (d : Samples) := removePhase (B1 d) (v1 d)

theorem Q0_ok (d : Samples) : pairGate (Q0 d) ∈ SU P ∧ A0 d = (u0 d).val • Q0 d :=
  remove_ok (A0_spectrum d).1 _ (phaseOf_power _)

theorem Q1_ok (d : Samples) : pairGate (Q1 d) ∈ SU P ∧ A1 d = (u1 d).val • Q1 d :=
  remove_ok (A1_unit d) _ (phaseOf_power _)

theorem Q2_ok (d : Samples) : pairGate (Q2 d) ∈ SU P ∧ B0 d = (v0 d).val • Q2 d :=
  remove_ok (back_ok d).1 _ (phaseOf_power _)

theorem Q3_ok (d : Samples) : pairGate (Q3 d) ∈ SU P ∧ B1 d = (v1 d).val • Q3 d :=
  remove_ok (back_ok d).2.1 _ (v1_power d)

theorem Q0_cost : Ok live Q0 := removed_cost A0_cost u0_cost
theorem Q1_cost : Ok live Q1 := removed_cost A1_cost u1_cost
theorem Q2_cost : Ok live Q2 := removed_cost B0_cost v0_cost
theorem Q3_cost : Ok live Q3 := removed_cost B1_cost v1_cost

theorem pair_cost {J : Type} {F : Domain J} {X : J → M4} (h : Ok F X) :
    Ok F (fun j => pairGate (X j)) :=
  h.submatrix CenterBridge.idx CenterBridge.idx

theorem marker_zero (d : Samples) :
    Marker.F AxisTheorem.generators (Q1 d * (Q0 d)ᴴ) = 0 := by
  have h := relative_zero d
  rw [(Q0_ok d).2,(Q1_ok d).2] at h
  exact ExteriorPhase.marker (a:=u0 d) (b:=u1 d) h

def inputPair (d : Samples) := (pairGate (Q2 d))ᴴ * pairGate (Q3 d)
def outputPair (d : Samples) := pairGate (Q1 d) * (pairGate (Q0 d))ᴴ

theorem inputPair_cost : Ok live inputPair :=
  (pair_cost Q2_cost).adj.mul (pair_cost Q3_cost)

theorem outputPair_cost : Ok live outputPair :=
  (pair_cost Q1_cost).mul (pair_cost Q0_cost).adj

theorem inputPair_special (d : Samples) : inputPair d ∈ SU P :=
  Sectors.su_mul (Sectors.su_adj (Q2_ok d).1) (Q3_ok d).1

theorem outputPair_special (d : Samples) : outputPair d ∈ SU P :=
  Sectors.su_mul (Q1_ok d).1 (Sectors.su_adj (Q0_ok d).1)

end SU8.CompilerRun
