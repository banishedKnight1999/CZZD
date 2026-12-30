import SU8.Annihilator

/-! Leading zero coefficients can occur on exceptional inputs.
Padding by powers of X puts all annihilators at a common degree. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

variable {q : Val S ℤ[X]}

theorem Poly.ite (e : B S c) (h : Poly S p) (g : Poly S q) :
    Poly S (fun i x => if c i x then p i x else q i x) := by
  obtain ⟨d,u⟩ := h.degree
  obtain ⟨b,v⟩ := g.degree
  constructor
  · refine ⟨max d b,fun i x => ?_⟩
    split
    · exact (u i x).trans (le_max_left _ _)
    · exact (v i x).trans (le_max_right _ _)
  · intro j
    apply (Z.ite e (h.coeff j) (g.coeff j)).congr
    intro i x;dsimp only;split <;> rfl

theorem Poly.const (S : Stage) (p : ℤ[X]) : Poly S (fun _ _ => p) :=
  ⟨⟨_,fun _ _ => le_rfl⟩,fun _ => Z.const S _⟩

theorem Poly.shift (h : Poly S p) : Poly S (fun i x => X * p i x) := by
  obtain ⟨d,u⟩ := h.degree
  refine ⟨⟨1+d,fun i x => natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le (u i x))⟩,?_⟩
  rintro (_|j)
  · exact (Z.const S 0).congr fun _ _ => by simp
  · exact (h.coeff j).congr fun _ _ => (coeff_X_mul _ _).symm

def padDegree (p : ℤ[X]) : ℕ → ℤ[X]
  | 0 => p
  | j+1 => if p.coeff (j+1) = 0 then X * padDegree p j else p

theorem padding (p : ℤ[X]) {n : ℕ} (h : p.natDegree ≤ n) (e : p ≠ 0)
    {x : ℝ} (u : value p x = 0) :
    (padDegree p n).natDegree = n ∧ padDegree p n ≠ 0 ∧ value (padDegree p n) x = 0 := by
  induction n with
  | zero => exact ⟨by rw [padDegree];omega,e,u⟩
  | succ j ih =>
    rw [padDegree];split
    next b =>
      have l : p.natDegree ≤ j := by
        by_contra! w
        have t : p.natDegree = j+1 := by omega
        exact leadingCoeff_ne_zero.mpr e (by rw [leadingCoeff,t];exact b)
      obtain ⟨d,g,r⟩ := ih l
      refine ⟨?_,mul_ne_zero X_ne_zero g,?_⟩
      · rw [natDegree_mul X_ne_zero g,natDegree_X,d,add_comm]
      · unfold value at *
        rw [eval₂_mul,r,mul_zero]
    next b => exact ⟨le_antisymm h (le_natDegree_of_ne_zero b),e,u⟩

theorem Poly.pad (h : Poly S p) (n : ℕ) : Poly S (fun i x => padDegree (p i x) n) := by
  induction n with
  | zero => exact h
  | succ j ih =>
    simp only [padDegree]
    simpa only [decide_eq_true_eq] using
      Poly.ite ((h.coeff (j+1)).eq (Z.const S 0)) ih.shift h

end SU8.Circuit
