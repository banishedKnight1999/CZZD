import SU8.CubicQuotient
import SU8.RootTests

/-! Polynomial identities needed by the adjugate test. Normalization
uses the value of lambda at the chosen root, not a division by a
nonconstant polynomial. This preserves the derivative identity. -/
open Matrix Polynomial SU8.Elimination SU8.Projection SU8.Compiler
noncomputable section
namespace SU8.CubicColumns
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {R D : Type} [CommRing R] [CommRing D]
theorem map_powers (φ : R →+* D) (b : ℕ → R) (i : ℕ) (j : Fin 3) :
    φ (powers b i j) = powers (φ ∘ b) i j := by
  induction i generalizing j with
  | zero => fin_cases j <;> simp [powers]
  | succ i ih => fin_cases j <;> simp [powers,step,ih]

theorem map_col (φ : R →+* D) (m : ℕ) (b : ℕ → R) (i : ℕ) (j : Fin 3) :
    φ (col m b i j) = col m (φ ∘ b) i j := by
  rw [col,col,map_mul,map_pow,map_powers];rfl

theorem map_transform (φ : R →+* D) (m : ℕ) (b : ℕ → R) :
    φ.mapMatrix (transform m b) = transform m (φ ∘ b) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,transform,of_apply]
  split_ifs <;> simp [map_col]

theorem map_tail (φ : R →+* D) (m : ℕ) (b g : ℕ → R) :
    φ.mapMatrix (tailBlock m b g) = tailBlock m (φ ∘ b) (φ ∘ g) := by
  ext i j; simp only [RingHom.mapMatrix_apply,Matrix.map_apply,tailBlock,of_apply,
    map_sum,map_mul,map_col,Function.comp_apply]

variable {K : Type} [Field K] (m : ℕ) (b g : ℕ → K[X]) (z : K)

def normalizer := C (((b 3).eval z ^ (m+2))⁻¹)
def atRoot := normalizer m b z • tailBlock m b g
def multiplier := (transform m b).det * normalizer m b z ^ 3

theorem atRoot_eval (h : eval z (b 3) ≠ 0) :
    (evalRingHom z).mapMatrix (atRoot m b g z) =
      mult (monic (specialize b z)) (remCol m (specialize b z) (specialize g z) 0) := by
  have sm (a : K[X]) (X : Matrix (Fin 3) (Fin 3) K[X]) :
      (evalRingHom z).mapMatrix (a • X) = a.eval z • (evalRingHom z).mapMatrix X := by
    ext i j; simp
  rw [atRoot,sm,map_tail,normalizer,eval_C]
  exact matrix_formula (b:=specialize b z) h (specialize g z) m

theorem multiplier_ne (h : eval z (b 3) ≠ 0) : eval z (multiplier m b z) ≠ 0 := by
  rw [multiplier,eval_mul,eval_pow,normalizer,eval_C]
  refine mul_ne_zero ?_ (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ h)))
  change (evalRingHom z) (transform m b).det ≠ 0
  rw [RingHom.map_det,map_transform]
  exact invertible m (b:=specialize b z) h

theorem atRoot_det :
    (syl 3 m b g).det * multiplier m b z = (atRoot m b g z).det * b 3^m := by
  rw [multiplier,← mul_assoc,identity,atRoot,det_smul,Fintype.card_fin]
  ring

theorem divisor (h : eval z (b 3) ≠ 0) (hm : 0 < m)
    (ht : eval z (syl 3 m b g).det ≠ 0) (x : K) (e : cubic (monic (specialize b z)) x = 0) :
    atLine m (specialize g z) (some x) ≠ 0 := by
  rw [specialize_det] at ht
  intro hg
  apply ht
  apply common_root (by decide) hm _ _ hg
  rw [eval_cubic (b:=specialize b z) h,e,mul_zero]

end SU8.CubicColumns
