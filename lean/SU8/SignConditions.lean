import SU8.SignDomain

/-! Boolean combinations, comparisons and finite tests
are closed operations on the same domain. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}

theorem Test.true (F : Domain D) : Test F (fun _ => True) := by
  simpa [Test,bit] using Reg.one F

theorem Test.false (F : Domain D) : Test F (fun _ => False) := by
  simpa [Test,bit] using Reg.zero F

theorem Test.const (F : Domain D) (p : Prop) : Test F (fun _ => p) := by
  by_cases h : p
  · simpa only [h] using Test.true F
  simpa only [h] using Test.false F

theorem Test.not (a : Test F u) : Test F (fun d => ¬u d) := by
  apply ((Reg.one F).sub a.asReal).congr
  intro d;by_cases e : u d <;> simp [bit,e]

theorem Test.and (a : Test F u) (b : Test F v) : Test F (fun d => u d ∧ v d) := by
  apply (a.asReal.mul b.asReal).congr
  intro d;by_cases e : u d <;> simp [bit,e]

theorem Test.or (a : Test F u) (b : Test F v) : Test F (fun d => u d ∨ v d) :=
  (a.not.and b.not).not.congr fun _ => by tauto

theorem Test.imp (a : Test F u) (b : Test F v) : Test F (fun d => u d → v d) :=
  (a.not.or b).congr fun _ => by tauto

theorem Test.iff (a : Test F u) (b : Test F v) : Test F (fun d => u d ↔ v d) :=
  ((a.imp b).and (b.imp a)).congr fun _ => by tauto

theorem Test.all (s : Finset H) {w : H → D → Prop} (a : ∀ j ∈ s, Test F (w j)) :
    Test F (fun d => ∀ j ∈ s, w j d) := by
  induction s using Finset.induction_on with
  | empty => simpa using Test.true F
  | @insert j s e ih =>
    simp only [Finset.forall_mem_insert]
    exact (a j (by simp)).and (ih fun k hk => a k (Finset.mem_insert_of_mem hk))

theorem Test.univ [Finite H] {w : H → D → Prop} (a : ∀ j, Test F (w j)) :
    Test F (fun d => ∀ j, w j d) := by
  letI := Fintype.ofFinite H
  simpa using Test.all (w:=w) Finset.univ (fun j _ => a j)

theorem Test.any [Finite H] {w : H → D → Prop} (a : ∀ j, Test F (w j)) :
    Test F (fun d => ∃ j, w j d) :=
  (Test.univ (w:=fun j d => ¬w j d) (fun j => (a j).not)).not.congr fun _ => by simp

theorem Reg.eq (a : Reg F f) (b : Reg F g) : Test F (fun d => f d = g d) :=
  (a.sub b).nonzero.not.congr fun _ => by simp [sub_eq_zero]

theorem Reg.ne (a : Reg F f) (b : Reg F g) : Test F (fun d => f d ≠ g d) :=
  (a.eq b).not

theorem Reg.lt (a : Reg F f) (b : Reg F g) : Test F (fun d => f d < g d) :=
  (b.sub a).positive.congr fun _ => by simp

theorem Reg.le (a : Reg F f) (b : Reg F g) : Test F (fun d => f d ≤ g d) :=
  (b.lt a).not.congr fun _ => by simp

end SU8.SignTable
