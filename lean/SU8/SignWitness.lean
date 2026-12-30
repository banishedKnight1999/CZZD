import SU8.FormRoots
import SU8.SignProjection

/-! Every satisfiable univariate test admits a fast
selection by a finite scan of real-root candidates. A prescribed
unique value is computed by this scan. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}
open SU8.Circuit
variable {S : Stage}

def Selects (F : Domain D) :=
  ∀ ⦃P : D × ℝ → Prop⦄, Test F.extend P →
    ∃ y, Reg F y ∧ ∀ d, (∃ x, P (d,x)) → P (d,y d)

theorem Test.find (h : Test F.extend P) (s : Finset (D → ℝ)) (a : ∀ y ∈ s, Reg F y) :
    ∃ y, Reg F y ∧ ∀ d, (∃ f ∈ s, P (d,f d)) → P (d,y d) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Reg.zero F,by simp⟩
  | @insert y s _ ih =>
    obtain ⟨g,b,v⟩ := ih (fun z hz => a z (Finset.mem_insert_of_mem hz))
    have w := a y (by simp)
    refine ⟨_,Reg.branch (h.specialize w) w b,?_⟩
    rintro d ⟨f,e,p⟩
    split
    · assumption
    next z =>
      exact v d ⟨f,(Finset.mem_insert.mp e).resolve_left (by rintro rfl;contradiction),p⟩

theorem selectable (S : Stage) : Selects (online S) := by
  intro P h
  obtain ⟨p,b,e,v⟩ := h.samples
  obtain ⟨s,a,w⟩ := b.online_roots
  obtain ⟨y,g,t⟩ := h.find s a
  refine ⟨y,g,fun d r => ?_⟩
  obtain ⟨x,m,u⟩ := v d r
  obtain ⟨f,hf,eq⟩ := w d x (e d) m
  exact t d ⟨f,hf,by rw [eq];exact u⟩

theorem Selects.exact (t : Selects F) (h : Test F.extend P) (a : ∀ d x, P (d,x) ↔ x = f d) :
    Reg F f := by
  obtain ⟨y,g,v⟩ := t h
  exact g.congr fun d => (a d _).mp (v d ⟨_,(a d _).mpr rfl⟩)

end SU8.SignTable
