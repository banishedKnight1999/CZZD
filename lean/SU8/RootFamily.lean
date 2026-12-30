import SU8.BitCost

/-! A single annihilating expression for all specializations of a
fixed-degree integer equation and a polynomial in its chosen root.
The root need not be simple. No root index or Sturm data is input. -/
open SU8.BitCost Finset
noncomputable section
namespace SU8.RootFamily
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

abbrev Ring := Symbols ℕ

/-- First n+1 variables give the defining equation. Further variables
can be used in polynomial expressions in the selected root. -/
structure Point (n : ℕ) where
  x : ℕ → ℤ
  z : ℝ
  lead : (x n : ℝ) ≠ 0
  eqn : (∑ i ∈ range (n+1), (x i : ℝ) * z^i) = 0

abbrev Family (n : ℕ) := Point n → ℝ

def useX (n : ℕ) : Ring →+* Family n :=
  Pi.ringHom (fun a : Point n => realEval a.x)

local instance inst (n : ℕ) : Algebra Ring (Family n) := (useX n).toAlgebra

variable {n : ℕ}

theorem coord (i : ℕ) (a : Point n) :
    algebraMap Ring (Family n) (MvPolynomial.X i) a = (a.x i : ℝ) := by
  change (realEval a.x) (MvPolynomial.X i) = _
  simp [realEval]

theorem base (f : Ring) : Scaled Ring (algebraMap Ring (Family n) f) :=
  scaled_rational _ f 1 (by simp) (by simp)

theorem leading (n : ℕ) : IsUnit (algebraMap Ring (Family n) (MvPolynomial.X n)) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨fun a => (a.x n : ℝ)⁻¹,?_⟩
  funext a
  rw [Pi.mul_apply,coord,Pi.one_apply,mul_inv_cancel₀ a.lead]

def coeff (i : Fin n) : Family n := fun a => a.x i.val / (a.x n : ℝ)

theorem coeff_scaled (i : Fin n) : Scaled Ring (coeff i) := by
  refine scaled_rational _ (MvPolynomial.X i.val) (MvPolynomial.X n) (leading _) ?_
  funext a
  rw [Pi.mul_apply,coord,coord,coeff,mul_div_cancel₀ _ a.lead]

def root (n : ℕ) : Family n := Point.z

theorem scaled [Nonempty (Point n)] : Scaled Ring (root n) := by
  refine scaled_choice (coeff (n:=n)) coeff_scaled ?_
  funext a
  simp only [Pi.add_apply,sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.zero_apply,root,coeff]
  have h := a.eqn
  rw [sum_range_succ,← Fin.sum_univ_eq_sum_range] at h
  apply (mul_eq_zero.mp (show (a.x n : ℝ) * _ = 0 from ?_)).resolve_left a.lead
  rw [mul_add,mul_sum]
  simp_rw [← mul_assoc,mul_div_cancel₀ _ a.lead]
  exact h

theorem power [Nonempty (Point n)] (k : ℕ) : Scaled Ring ((root n)^k) := by
  induction k with
  | zero => simpa using (base (n:=n) 1)
  | succ k ih => rw [pow_succ];exact scaled_mul ih scaled

def poly (n : ℕ) (s : Finset ℕ) : Family n :=
  ∑ i ∈ s, algebraMap Ring (Family n) (MvPolynomial.X (n+1+i)) * root n ^ i

theorem poly_scaled [Nonempty (Point n)] (s : Finset ℕ) : Scaled Ring (poly n s) := by
  induction s using Finset.induction_on with
  | empty => simpa [poly] using (base (n:=n) 0)
  | @insert i s hi ih =>
    rw [poly,sum_insert hi]
    exact scaled_add (scaled_mul (base _) (power _)) ih

theorem uniform (n k : ℕ) :
    ∃ fs : List (Formula ℕ), ∀ (a : Point n) (v : ℕ), 1 ≤ v → (∀ i, |a.x i| ≤ 2^v) →
    presents (weight fs*v) (fs.map (run a.x))
      (∑ i ∈ range k, (a.x (n+1+i) : ℝ) * a.z ^ i) := by
  cases isEmpty_or_nonempty (Point n) with
  | inl h => exact ⟨[], fun a => isEmptyElim a⟩
  | inr h =>
    obtain ⟨fs,hf⟩ := chain_height (poly_scaled (n:=n) (range k))
    refine ⟨fs,fun a v hv hw => ?_⟩
    have e := (hf a.x v hv hw (Pi.evalRingHom (fun _ => ℝ) a) rfl).2
    change presents _ _ (poly n (range k) a) at e
    simpa only [poly,sum_apply,Pi.mul_apply,Pi.pow_apply,coord,root] using e

end SU8.RootFamily
