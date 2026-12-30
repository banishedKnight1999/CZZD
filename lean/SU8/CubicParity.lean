import SU8.CubicSylvester
import Mathlib.GroupTheory.Perm.Fin

/-! Determinant of the column transformation. Moving the first
three rows past m rows contributes the sign (-1)^(3m). -/
open Matrix Equiv
noncomputable section
namespace SU8.CubicColumns
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

def rotate (m : ℕ) : Perm (Fin (m+3)) := finRotate (m+3)^3

theorem rotate_val (m : ℕ) (i : Fin (m+3)) :
    (rotate m i).val = (i.val+3) % (m+3) := by
  have h : (1:Fin (m+3)).val = 1 := Fin.val_one _
  simp only [rotate,pow_succ,pow_zero,one_mul,Perm.mul_apply,finRotate_succ_apply,
    Fin.val_add,h,Nat.mod_add_mod]

theorem rotate_high {m : ℕ} (i : Fin m) : (rotate m (Fin.castAdd 3 i)).val = i.val+3 := by
  rw [rotate_val]
  exact Nat.mod_eq_of_lt (Nat.add_lt_add_right i.isLt 3)

theorem rotate_low {m : ℕ} (i : Fin 3) : (rotate m (Fin.natAdd m i)).val = i.val := by
  rw [rotate_val]
  change (m+i.val+3)%(m+3) = _
  rw [show m+i.val+3 = i.val+(m+3) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem rotate_even {m : ℕ} (h : Even m) : Perm.sign (rotate m) = 1 := by
  rw [rotate,map_pow,sign_finRotate,show (-1:ℤˣ)^(m+2) = 1 from
    Even.neg_one_pow (h.add (by decide)),one_pow]

variable {R : Type} [CommRing R] {m : ℕ} (b : ℕ → R)
def triangular (m : ℕ) (b : ℕ → R) :=
  ((transform m b).submatrix (rotate m) id).submatrix (plane m) (plane m)

theorem upperId (m : ℕ) : (triangular m b).toBlocks₁₁ = 1 := by
  ext i j
  change transform m b (rotate m (Fin.castAdd 3 i)) (Fin.castAdd 3 j) = _
  rw [high,rotate_high,one_apply]
  simp [Fin.val_inj]

theorem lowerZero (m : ℕ) : (triangular m b).toBlocks₂₁ = 0 := by
  ext i j
  change transform m b (rotate m (Fin.natAdd m i)) (Fin.castAdd 3 j) = 0
  rw [high,rotate_low,if_neg (by omega)]

theorem lowerId (m : ℕ) :
    (triangular m b).toBlocks₂₂ = (b 3)^(m+2) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  change transform m b (rotate m (Fin.natAdd m i)) (Fin.natAdd m j) = _
  rw [low,rotate_low,initial,smul_apply,one_apply]
  split <;> simp

theorem transform_det (h : Even m) :
    (transform m b).det = ((b 3)^(m+2))^3 := by
  have e : (triangular m b).det = (transform m b).det := by
    rw [triangular,det_submatrix_equiv_self,det_permute,rotate_even h]
    simp
  rw [← e,← fromBlocks_toBlocks (triangular m b),lowerZero,upperId,lowerId,
    det_fromBlocks_zero₂₁,det_one,one_mul,det_smul,Fintype.card_fin,det_one,mul_one]

end SU8.CubicColumns
