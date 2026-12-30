import SU8.ComplexHeight

/-! One height estimate works for every squared separation between
two complex roots. The roots may coincide, and the polynomial need
not be square-free. -/
open Polynomial Finset SU8.BitCost SU8.IsolationDisk SU8.ComplexHeight
open scoped ComplexConjugate
noncomputable section
namespace SU8.SpectrumHeight
set_option maxHeartbeats 900000
abbrev Ring := Symbols ℕ

structure Point (n : ℕ) where
  p : ℤ[X]
  nonzero : p ≠ 0
  degree : p.natDegree = n
  z : ℂ
  w : ℂ
  first : zeroAt p z
  second : zeroAt p w

abbrev Family (n : ℕ) := Point n → ℂ

def useX (n : ℕ) : Ring →+* Family n :=
  Pi.ringHom (fun a : Point n => evalC a.p.coeff)

local instance inst (n : ℕ) : Algebra Ring (Family n) := (useX n).toAlgebra

variable {n : ℕ}

theorem lead (a : Point n) : (a.p.coeff n : ℂ) ≠ 0 := by
  rw [show a.p.coeff n = a.p.leadingCoeff from congrArg a.p.coeff a.degree.symm]
  exact_mod_cast (leadingCoeff_ne_zero.mpr a.nonzero : a.p.leadingCoeff ≠ 0)

theorem coord (i : ℕ) (a : Point n) :
    algebraMap Ring (Family n) (MvPolynomial.X i) a = (a.p.coeff i : ℂ) := by
  change (evalC a.p.coeff) (MvPolynomial.X i) = _
  simp [evalC,realEval]

def coeff (i : Fin n) : Family n := fun a => a.p.coeff i.val / (a.p.coeff n : ℂ)

theorem coeff_scaled (i : Fin n) : Scaled Ring (coeff i) := by
  refine scaled_rational _ (MvPolynomial.X i.val) (MvPolynomial.X n) ?_ ?_
  · rw [isUnit_iff_exists_inv]
    refine ⟨fun a => (a.p.coeff n : ℂ)⁻¹,?_⟩
    funext a
    rw [Pi.mul_apply,coord,Pi.one_apply,mul_inv_cancel₀ (lead a)]
  · funext a
    rw [Pi.mul_apply,coord,coord,coeff,mul_div_cancel₀ _ (lead a)]

theorem root [Nonempty (Point n)] {f : Family n} (hf : ∀ a, zeroAt a.p (f a)) :
    Scaled Ring f := by
  refine scaled_choice (coeff (n:=n)) coeff_scaled ?_
  funext a
  simp only [Pi.add_apply,sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.zero_apply,coeff]
  have h := hf a
  rw [zeroAt,eval₂_eq_sum_range,a.degree,sum_range_succ,← Fin.sum_univ_eq_sum_range] at h
  apply (mul_eq_zero.mp (show (a.p.coeff n : ℂ) * _ = 0 from ?_)).resolve_left (lead a)
  rw [mul_add,mul_sum]
  simp_rw [← mul_assoc,mul_div_cancel₀ _ (lead a)]
  exact h

def delta (n : ℕ) : Family n :=
  (Point.z - Point.w) * ((fun a => conj a.z) - (fun a => conj a.w))

theorem scaled [Nonempty (Point n)] : Scaled Ring (delta n) := by
  rw [delta,sub_eq_add_neg,sub_eq_add_neg]
  exact scaled_mul (scaled_add (root Point.first) (scaled_neg (root Point.second)))
    (scaled_add (root (fun a => conjugate a.first))
      (scaled_neg (root (fun a => conjugate a.second))))

theorem eval_delta (a : Point n) : delta n a = ((dist a.z a.w ^ 2 : ℝ):ℂ) := by
  rw [delta,Pi.mul_apply,Pi.sub_apply,Pi.sub_apply,← map_sub,Complex.mul_conj,
    dist_eq_norm,Complex.normSq_eq_norm_sq]

theorem distances (n : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (p : ℤ[X]) (v : ℕ), p.natDegree = n → p ≠ 0 →
      1 ≤ v → RootFamily.small p v → ∀ z w, zeroAt p z → zeroAt p w →
      ∃ l : List ℤ, presents (C*v) l (dist z w ^ 2) := by
  cases isEmpty_or_nonempty (Point n) with
  | inl h =>
    refine ⟨1,le_rfl,?_⟩
    intro p _ hn hp _ _ z w hz hw
    exact isEmptyElim (show Point n from ⟨p,hp,hn,z,w,hz,hw⟩)
  | inr h =>
    obtain ⟨fs,hf⟩ := real_height (scaled (n:=n))
    refine ⟨weight fs,by unfold weight;omega,?_⟩
    intro p v hn hp hv hs z w hz hw
    let a : Point n := ⟨p,hp,hn,z,w,hz,hw⟩
    exact ⟨_,hf p.coeff v hv hs (Pi.evalRingHom (fun _ => ℂ) a) rfl _ (eval_delta a)⟩

end SU8.SpectrumHeight
