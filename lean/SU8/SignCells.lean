import SU8.CellPolynomial
import SU8.SignVariable

/-! Rolle's theorem supplies an interior point between
consecutive roots. A unit shift suffices for each exterior interval. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}

def lower (p : ℝ[X]) (x t : ℝ) :=
  p.eval t = 0 ∧ t < x ∧ ∀ z, p.eval z = 0 → z < x → z ≤ t

def upper (p : ℝ[X]) (x t : ℝ) :=
  p.eval t = 0 ∧ x < t ∧ ∀ z, p.eval z = 0 → x < z → t ≤ z

theorem left_cell (hp : p ≠ 0) (x : ℝ) :
    (∃ t, lower p x t) ∨ (∀ z, p.eval z = 0 → x ≤ z) := by
  by_cases e : ∀ z, p.eval z = 0 → x ≤ z
  · exact Or.inr e
  push_neg at e
  obtain ⟨y,t,v⟩ := e
  let s := p.roots.toFinset.filter (· < x)
  have u (z : ℝ) : z ∈ s ↔ p.eval z = 0 ∧ z < x := by
    simp [s,mem_roots hp,IsRoot.def]
  have hs : s.Nonempty := ⟨y,(u y).mpr ⟨t,v⟩⟩
  obtain ⟨a,b⟩ := (u _).mp (s.max'_mem hs)
  exact .inl ⟨_,a,b,fun z f g => s.le_max' z ((u z).mpr ⟨f,g⟩)⟩

theorem right_cell (hp : p ≠ 0) (x : ℝ) :
    (∃ t, upper p x t) ∨ (∀ z, p.eval z = 0 → z ≤ x) := by
  by_cases e : ∀ z, p.eval z = 0 → z ≤ x
  · exact Or.inr e
  push_neg at e
  obtain ⟨y,t,v⟩ := e
  let s := p.roots.toFinset.filter (x < ·)
  have u (z : ℝ) : z ∈ s ↔ p.eval z = 0 ∧ x < z := by
    simp [s,mem_roots hp,IsRoot.def]
  have hs : s.Nonempty := ⟨y,(u y).mpr ⟨t,v⟩⟩
  obtain ⟨a,b⟩ := (u _).mp (s.min'_mem hs)
  exact .inl ⟨_,a,b,fun z f g => s.min'_le z ((u z).mpr ⟨f,g⟩)⟩

theorem sample (hp : p ≠ 0) (x : ℝ) :
    ∃ y, (cells p).eval y = 0 ∧ (x = y ∨ ∀ z ∈ uIcc x y, p.eval z ≠ 0) := by
  by_cases t : p.eval x = 0
  · exact ⟨x,at_root t,Or.inl rfl⟩
  rcases left_cell hp x with ⟨l,a,b,c⟩|c <;>
    rcases right_cell hp x with ⟨r,d,e,f⟩|f
  · obtain ⟨y,⟨s,u⟩,hy⟩ := between hp a d (b.trans e)
    refine ⟨y,hy,Or.inr ?_⟩
    intro z hz h
    rw [mem_uIcc] at hz
    rcases lt_or_gt_of_ne (show z ≠ x by rintro rfl;contradiction) with v|v
    · have g := c z h v
      rcases hz with h'|h' <;> linarith
    have g := f z h v
    rcases hz with h'|h' <;> linarith
  · refine ⟨l+1,after_root a,Or.inr ?_⟩
    intro z hz h
    have g := c z h (lt_of_le_of_ne (f z h) (by rintro rfl;contradiction))
    rcases mem_uIcc.mp hz with h'|h' <;> linarith
  · refine ⟨r-1,before_root d,Or.inr ?_⟩
    intro z hz h
    have g := f z h (lt_of_le_of_ne (c z h) (by rintro rfl;contradiction))
    rcases mem_uIcc.mp hz with h'|h' <;> linarith
  · refine ⟨0,at_zero _,Or.inr ?_⟩
    intro z _ h
    exact t ((le_antisymm (f z h) (c z h)) ▸ h)

theorem Test.samples (h : Test F.extend P) :
    ∃ a, Form F a ∧ (∀ d, a d ≠ 0) ∧ ∀ d, (∃ x, P (d,x)) →
      ∃ x, (a d).eval x = 0 ∧ P (d,x) := by
  obtain ⟨a,b,e,w⟩ := h.condition.indicator.support
  refine ⟨_,b.cells,fun d => cells_ne (e d),?_⟩
  rintro d ⟨x,hx⟩
  obtain ⟨y,hy,g⟩ := sample (e d) x
  refine ⟨y,hy,?_⟩
  rcases g with rfl|g
  · exact hx
  have t := w d x y g
  by_contra v
  simp [bit,hx,v] at t

end SU8.SignTable
