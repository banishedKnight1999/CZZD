import SU8.SignWitness

/-! Real coordinates on finite data types. A condition on
these types can be tested after any substitution of accessible
coordinates for its arguments. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

variable {D H J α β γ : Type} {F : Domain D} {G : Domain H} {e : D → H}

class Coordinates (α : Type) where
  check : {D : Type} → Domain D → (D → α) → Prop
  substitute : ∀ {D H} {F : Domain D} {G : Domain H} {e : D → H} {x : H → α},
    Change F G e → check G x → check F (fun d => x (e d))

def Ok [Coordinates α] (F : Domain D) (x : D → α) := Coordinates.check F x

def Formula [Coordinates α] (F : Domain D) (p : D → α → Prop) :=
  ∀ ⦃H : Type⦄ ⦃G : Domain H⦄ ⦃e : H → D⦄ ⦃y : H → α⦄,
    Change G F e → Ok G y → Test G (fun d => p (e d) (y d))

class Solvable (α : Type) [Coordinates α] : Prop where
  project : ∀ {D} {F : Domain D} {p : D → α → Prop}, Formula F p →
    Test F (fun d => ∃ y, p d y)
  pick : ∀ {D} {F : Domain D} {p : D → α → Prop}, Selects F → Formula F p →
    (∀ d, ∃ y, p d y) → ∃ y, Ok F y ∧ ∀ d, p d (y d)

theorem Ok.congr [Coordinates α] {x y : D → α} (h : Ok F x) (g : ∀ d, x d = y d) : Ok F y :=
  funext g ▸ h

theorem Ok.pull [Coordinates α] {x : H → α} (h : Ok G x) (g : Change F G e) :
    Ok F (fun d => x (e d)) := Coordinates.substitute g h

theorem Formula.exists_test [Coordinates α] [Solvable α] {p : D → α → Prop} (a : Formula F p) :
    Test F (fun d => ∃ y, p d y) := Solvable.project a

theorem Formula.all_test [Coordinates α] [Solvable α] {p : D → α → Prop} (a : Formula F p) :
    Test F (fun d => ∀ y, p d y) := by
  have t : Formula F (fun d y => ¬p d y) := by
    intro H G e y u v
    exact (a u v).not
  exact t.exists_test.not.congr fun _ => by simp

theorem Formula.witness [Coordinates α] [Solvable α] {p : D → α → Prop}
    (a : Formula F p) (t : Selects F) (b : ∀ d, ∃ y, p d y) :
    ∃ y, Ok F y ∧ ∀ d, p d (y d) := Solvable.pick t a b

theorem Formula.unique [Coordinates α] [Solvable α] {p : D → α → Prop}
    (a : Formula F p) (t : Selects F) {x : D → α} (b : ∀ d y, p d y ↔ y = x d) : Ok F x := by
  obtain ⟨y,h,g⟩ := a.witness t fun d => ⟨_,(b d _).mpr rfl⟩
  exact h.congr fun d => (b d _).mp (g d)

instance realCoordinates : Coordinates ℝ where
  check := Reg
  substitute := fun g h => g h

theorem Reg.ok {x : D → ℝ} (a : Reg F x) : Ok F x := a
theorem Ok.real {x : D → ℝ} (a : Ok F x) : Reg F x := a

theorem Formula.variable {p : D → ℝ → Prop} (a : Formula F p) :
    Test F.extend (fun w => p w.1 w.2) := a (Change.fst F) (Reg.coordinate F).ok

instance realSolvable : Solvable ℝ where
  project a := a.variable.project
  pick t a b := by
    obtain ⟨y,h,g⟩ := t a.variable
    exact ⟨y,h,fun d => g d (b d)⟩

end SU8.SignTable
