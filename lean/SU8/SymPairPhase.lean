import SU8.Cartan

/-! # From coincident squared cosines to signed Bell coincidences

Equality of the real parts squared of the doubled phases gives four
possibilities.  Keeping both signs avoids branch choices at the endpoints.
-/

open Matrix SU8.Word SU8.Cartan SU8.Fiber SU8.Marker SU8.Selection
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.SymPair

theorem root_cases {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : u.re ^ 2 = v.re ^ 2) :
    u = v ∨ u = -v ∨ u = conj v ∨ u = -conj v := by
  have hi : u.im ^ 2 = v.im ^ 2 := by
    have h₁ := Complex.sq_norm u
    have h₂ := Complex.sq_norm v
    rw [hu,Complex.normSq_apply] at h₁
    rw [hv,Complex.normSq_apply] at h₂
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with hi|hi
  · exact Or.inl (Complex.ext he hi)
  · exact Or.inr (Or.inr (Or.inl (Complex.ext he hi)))
  · exact Or.inr (Or.inr (Or.inr (Complex.ext he (by simp [hi]))))
  · exact Or.inr (Or.inl (Complex.ext he hi))

theorem phase_eq {u v t : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : u ^ 2 = t * v ^ 2) :
    u * conj v = t * (conj u * v) := by
  calc
    _ = u ^ 2 * conj u * conj v := by
      rw [pow_two,mul_assoc u u,mul_comm u (conj u),norm_cancel hu,mul_one]
    _ = t * (conj u * v) * (conj v * v) := by rw [h]; ring
    _ = _ := by rw [norm_cancel hv,mul_one]

theorem phase_cases (x y : S1) (h : (x.val ^ 2).re ^ 2 = (y.val ^ 2).re ^ 2) :
    x.val * conj y.val = conj x.val * y.val ∨
    x.val * conj y.val = -(conj x.val * y.val) ∨
    x.val * y.val = conj x.val * conj y.val ∨
    x.val * y.val = -(conj x.val * conj y.val) := by
  rcases root_cases (u:=x.val ^ 2) (v:=y.val ^ 2)
      (by rw [norm_pow,x.property,one_pow]) (by rw [norm_pow,y.property,one_pow]) h
      with he|he|he|he
  · exact Or.inl (by simpa using phase_eq (t:=1) x.property y.property (by simpa using he))
  · exact Or.inr (Or.inl (by simpa using phase_eq (t:=-1) x.property y.property (by simpa using he)))
  · rw [map_pow] at he
    have hy : ‖conj y.val‖ = 1 := by rw [Complex.norm_conj,y.property]
    exact Or.inr (Or.inr (Or.inl (by simpa using phase_eq (t:=1) x.property hy (by simpa using he))))
  · rw [map_pow] at he
    have hy : ‖conj y.val‖ = 1 := by rw [Complex.norm_conj,y.property]
    exact Or.inr (Or.inr (Or.inr (by simpa using phase_eq (t:=-1) x.property hy (by simpa using he))))

end SU8.SymPair
