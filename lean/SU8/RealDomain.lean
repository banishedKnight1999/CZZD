import SU8.SignVariable
import SU8.AlgebraicSelection

/-! Instantiate the real-coordinate calculus with fast
algebraic registers on the raw binary inputs. -/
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

theorem fast_sign {r : Values S} (h : A S r) : A S (fun i x => sgn (r i x)) := by
  have z := A.zero S
  have o := A.one S
  apply (A.ite h.positive o (A.ite (h.lt z) o.neg z)).congr
  intro i x; simp [sgn]

def online (S : Stage) : Domain (Points S) where
  run f := A S (fun i x => f ⟨i,x⟩)
  zero := A.zero S
  one := A.one S
  add := A.add
  neg := A.neg
  mul := A.mul
  inv := A.inv
  sign := fast_sign

theorem online_iff {f : Points S → ℝ} :
    Reg (online S) f ↔ A S (fun i x => f ⟨i,x⟩) := Iff.rfl

theorem test_iff {p : Points S → Prop} [∀ d, Decidable (p d)] :
    Test (online S) p ↔ B S (fun i x => decide (p ⟨i,x⟩)) := by
  constructor
  · intro t
    apply (online_iff.mp t.asReal).positive.congr
    intro i x;by_cases e : p ⟨i,x⟩ <;> simp [bit,e]
  intro t
  apply online_iff.mpr
  apply (A.ite t (A.one S) (A.zero S)).congr
  intro i x;simp [bit]

theorem degree_normal {n : ℕ} (hp : p ≠ 0) (hn : p.natDegree = n) (h : p.eval x = 0) :
    monicAt (fun j : Fin n => p.coeff j.val / p.coeff n) x = 0 := by
  subst n
  have e := leadingCoeff_ne_zero.mpr hp
  rw [eval_eq_sum_range,Finset.sum_range_succ,← Fin.sum_univ_eq_sum_range] at h
  apply (mul_eq_zero.mp (show p.leadingCoeff * _ = 0 from ?_)).resolve_left e
  simp only [monicAt,mul_add,Finset.mul_sum,← mul_assoc,coeff_natDegree,mul_div_cancel₀ _ e]
  exact h

end SU8.SignTable
