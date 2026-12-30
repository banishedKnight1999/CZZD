import SU8.Weight
import SU8.MarkerDegree

/-! Extension of the two bounds to polynomial rings. The same rule
handles the variables (z,c) and the quartic variables (t,χ). -/
open Polynomial Finset
noncomputable section
namespace SU8.Weight

variable {R : Type} [CommRing R] {v d e : B} {x : R}

def flat (R : Type) [CommRing R] : Rule R where
  has d x := x = 0 ∨ 0 ≤ d
  zero _ := Or.inl rfl
  one := Or.inr le_rfl
  add := by
    rintro d x y (rfl|h) k
    · rwa [zero_add]
    · exact Or.inr h
  neg := by
    rintro d x (rfl|h)
    · exact Or.inl neg_zero
    · exact Or.inr h
  mul := by
    rintro d e x y (rfl|h) (rfl|k)
    · exact Or.inl (zero_mul _)
    · exact Or.inl (zero_mul _)
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨add_nonneg h.1 k.1,add_nonneg h.2 k.2⟩
  mono := by
    rintro d e x h (rfl|k)
    · exact Or.inl rfl
    · exact Or.inr (k.trans h)

namespace Rule

variable (f : Rule R)
def poly (v : B) : Rule R[X] where
  has d p := ∀ i : ℕ, f.has (d-i•v) (p.coeff i)
  zero d i := by rw [coeff_zero];exact f.zero _
  one := by
    intro i
    rw [coeff_one]
    split
    next h => subst i;rw [zero_smul,sub_zero];exact f.one
    next => exact f.zero _
  add h k i := by rw [coeff_add];exact f.add (h i) (k i)
  neg h i := by rw [coeff_neg];exact f.neg (h i)
  mul := by
    intro d e x y h k i
    rw [coeff_mul]
    apply f.sum
    rintro ⟨a,b⟩ hab
    have he : a+b=i := mem_antidiagonal.mp hab
    subst i
    rw [add_smul,show d+e-(a•v+b•v)=d-a•v+(e-b•v) by abel]
    exact f.mul (h a) (k b)
  mono h k i := f.mono ⟨sub_le_sub_right h.1 _,sub_le_sub_right h.2 _⟩ (k i)

theorem constant (v : B) (h : f.has d x) : (f.poly v).has d (C x) := by
  intro i
  rw [coeff_C]
  split
  next he => subst i;rw [zero_smul,sub_zero];exact h
  next => exact f.zero _

theorem variable_bound (v : B) : (f.poly v).has v X := by
  intro i
  rw [coeff_X]
  split
  next he => subst i;rw [one_smul,sub_self];exact f.one
  next => exact f.zero _

end Rule

abbrev Two (R : Type) [CommRing R] := (R[X])[X]
def axes (R : Type) [CommRing R] : Rule (Two R) :=
  ((flat R).poly (0,1)).poly (1,-1)

def z (R : Type) [CommRing R] : Two R := C X
def c (R : Type) [CommRing R] : Two R := X

theorem z_bound : (axes R).has (0,1) (z R) :=
  ((flat R).poly _).constant _ ((flat R).variable_bound _)
theorem c_bound : (axes R).has (1,-1) (c R) :=
  ((flat R).poly _).variable_bound _

theorem scalar (x : R) : (axes R).has 0 (C (C x)) :=
  ((flat R).poly _).constant _ ((flat R).constant _ (Or.inr le_rfl))

theorem support_bound {p : Two R} (h : (axes R).has d p) {i j : ℕ}
    (ne : (p.coeff i).coeff j ≠ 0) :
    (i:ℤ) ≤ d.1 ∧ (j:ℤ) ≤ d.2+i := by
  have he : 0 ≤ d-i•((1,-1):B)-j•((0,1):B) := (h i j).resolve_left ne
  have a := he.1
  have b := he.2
  simp at a b
  omega

theorem input_degree {p : Two R} {m k : ℕ} (h : (axes R).has (m,k) p) :
    p.natDegree ≤ m := by
  by_cases hp : p = 0
  · simp [hp]
  have hn := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  have a := (support_bound h (i:=p.natDegree) (j:=p.leadingCoeff.natDegree) hn).1
  dsimp only at a
  exact_mod_cast a

theorem offset {p : Two R} {m k : ℕ} (h : (axes R).has (m,k) p) :
    ResultantDegree.weighted m k 1 p.coeff := by
  intro i _
  rw [one_mul]
  by_cases hp : p.coeff i = 0
  · simp [hp]
  have hn := leadingCoeff_ne_zero.mpr hp
  have a := (support_bound h (i:=i) (j:=(p.coeff i).natDegree) hn).2
  dsimp only at a
  exact_mod_cast a

theorem repack {p : Two R} {m k : ℕ} (h : (axes R).has (m,k) p) :
    IntegralResidual.pack m p.coeff = p := by
  have hd := input_degree h
  apply Polynomial.ext
  intro i
  simp only [IntegralResidual.pack,finset_sum_coeff,coeff_C_mul_X_pow,
    Finset.sum_ite_eq,Finset.sum_ite_eq',mem_range]
  split
  next => rfl
  next e => exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

end SU8.Weight
