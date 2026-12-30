import SU8.FunctionRoots

/-! Pull a uniform dependence proof back to a family with more
points above each original input. Every point has the same
integer coefficient registers. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

variable {D : Type}

abbrev Points (S : Stage) := Σ i, S.In i

def pull (S : Stage) (f : D → Points S) : Values S →+* (D → ℝ) :=
  Pi.ringHom fun d => project S (f d).1 (f d).2

def extension (S : Stage) (f : D → Points S) : Algebra (Integers S) (D → ℝ) :=
  ((pull S f).comp (castValues S)).toAlgebra

theorem Dependency.pull (h : Dependency S r) (f : D → Points S) :
    letI := extension S f
    Scaled (Integers S) (Circuit.pull S f r) := by
  letI := extension S f
  let u : Values S →ₐ[Integers S] (D → ℝ) :=
    { Circuit.pull S f with commutes' := fun _ => rfl }
  obtain ⟨d,e,v⟩ := h
  refine ⟨d,e.map u,?_⟩
  obtain ⟨p,hp,q⟩ := v
  refine ⟨p,hp,?_⟩
  have b := congrArg (Circuit.pull S f) q
  rw [hom_eval₂,map_mul,map_zero] at b
  exact b

theorem in_fiber {f : D → Points S} (d : D) :
    letI := extension S f
    Compatible (S:=S) (f d).1 (f d).2 (Pi.evalRingHom (fun _ : D => ℝ) d) := by
  letI := extension S f
  rfl

def monicAt {n : ℕ} (f : Fin n → ℝ) (x : ℝ) := (∑ j, f j*x^j.val)+x^n

theorem all_fibers {n : ℕ} (c : Fin n → Values S) (h : ∀ j, Dependency S (c j))
    (f : D → Points S) (y : D → ℝ) (ne : Nonempty D)
    (e : ∀ d, y d = 0 ∨ monicAt (fun j => c j (f d).1 (f d).2) (y d) = 0) :
    letI := extension S f
    Scaled (Integers S) y := by
  letI := extension S f
  letI := ne
  let w : Fin (n+1) → D → ℝ := Fin.cases 0 (fun j => pull S f (c j))
  have a (j : Fin (n+1)) : Scaled (Integers S) (w j) := by
    cases j using Fin.cases with
    | zero =>
      change Scaled (Integers S) (0:D → ℝ)
      exact scaled_rational _ 0 1 (by simp) (by simp)
    | succ j => exact (h j).pull f
  apply scaled_choice w a
  funext d
  simp only [Fin.sum_univ_succ,Pi.add_apply,Pi.mul_apply,Pi.zero_apply,Pi.pow_apply,
    Finset.sum_apply,w,Fin.cases_zero,Fin.cases_succ,Fin.val_succ,zero_mul,zero_add,pow_succ]
  change (∑ j : Fin n, c j (f d).1 (f d).2 * (y d^j.val * y d)) + y d^n * y d = 0
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,← add_mul,mul_eq_zero]
  exact (e d).symm

end SU8.Circuit
