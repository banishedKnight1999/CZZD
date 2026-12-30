import SU8.FixedProxy

/-! Appendix C.1. Decide signs in row order. Unvisited rows of the
current chart are identity rows, so the determinant is precisely the
leading minor. Equality is resolved in favor of the positive sign. -/
open Matrix SU8.Proxy
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.PaperSigns
variable {n : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def score (C : M n) (a : Fin (n+1) → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  ‖(Proxy.chart C (Function.update a i z)).det‖

def update (C : M n) (a : Fin (n+1) → ℂ) (i : Fin (n+1)) :=
  Function.update a i (if score C a i (-1) ≤ score C a i 1 then 1 else -1)

theorem best (C : M n) (a : Fin (n+1) → ℂ) (i : Fin (n+1)) (hi : a i = 0) :
    ‖(Proxy.chart C a).det‖ ≤ ‖(Proxy.chart C (update C a i)).det‖ := by
  obtain ⟨z,hz,h⟩ := pick_sign (Proxy.chart C a).det ((Proxy.chart C a).updateRow i (C i)).det
  rw [← step_det C a i hi z] at h
  change _ ≤ score C a i z at h
  unfold update
  split
  · rename_i hh
    rcases hz with rfl|rfl
    · exact h
    · exact h.trans hh
  · rename_i hh
    rcases hz with rfl|rfl
    · exact h.trans (le_of_not_ge hh)
    · exact h

def rows (C : M n) : ℕ → Fin (n+1) → ℂ
  | 0 => 0
  | j+1 => if h : j < n+1 then update C (rows C j) ⟨j,h⟩ else rows C j

theorem consistent (C : M n) (j : ℕ) :
    (∀ i : Fin (n+1), i.val < j → rows C j i = 1 ∨ rows C j i = -1) ∧
    (∀ i : Fin (n+1), j ≤ i.val → rows C j i = 0) ∧
    1 ≤ ‖(Proxy.chart C (rows C j)).det‖ := by
  induction j with
  | zero =>
    have z : diagonal (0 : Fin (n+1) → ℂ) = 0 := by ext i j; simp [diagonal_apply]
    simp [rows,Proxy.chart,z]
  | succ j ih =>
    rw [rows]
    split
    · rename_i hj
      refine ⟨?_,?_,(ih.2.2).trans (best _ _ _ (ih.2.1 _ le_rfl))⟩
      · intro i hi
        by_cases e : i = ⟨j,hj⟩
        · subst i
          rw [update,Function.update_self]
          split <;> simp
        · rw [update,Function.update_of_ne e]
          apply ih.1
          have hn : i.val ≠ j := fun t => e (Fin.ext t)
          omega
      · intro i hi
        have e : i ≠ ⟨j,hj⟩ := fun hh => by subst i; simp at hi
        rw [update,Function.update_of_ne e]
        exact ih.2.1 i (by omega)
    · exact ⟨fun i _ => ih.1 i (by omega),fun i h => ih.2.1 i (by omega),ih.2.2⟩

def select (C : M n) (i : Fin (n+1)) : Bool := decide (rows C (n+1) i = 1)

theorem guaranteed (C : M n) : 1 ≤ ‖(1 + signs ℂ (select C) * C).det‖ := by
  obtain ⟨h,_,d⟩ := consistent C (n+1)
  have e : diagonal (rows C (n+1)) = signs ℂ (select C) := by
    unfold signs
    apply congrArg Matrix.diagonal
    funext i
    rcases h i i.isLt with t|t <;> norm_num [select,t]
  unfold Proxy.chart at d
  rw [e] at d;exact d

end SU8.PaperSigns
