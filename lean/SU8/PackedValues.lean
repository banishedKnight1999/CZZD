import SU8.PackedRing
import SU8.ResidueData

/-! Read the ascending coefficient lists already used by the
coprimality certificate into the polynomial quotient. -/
open Polynomial SU8.Residue SU8.Residue.Code
noncomputable section
namespace SU8.PackedLane
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def inject : K →+* Word where
  toFun := constant
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by rw [← field_value,← field_value,← field_value,map_add]
  map_mul' x y := by rw [← field_value,← field_value,← field_value,map_mul]

theorem inject_eq : inject = save.comp C := RingHom.ext (fun x => (field_value x).symm)

def digits : List ℕ → ℕ
  | [] => 0
  | a :: l => a % 1009 + base * digits l

theorem words (l : List ℕ) (n : ℕ) (h : l.length ≤ n) :
    encode n (L l).value = digits l := by
  induction l generalizing n with
  | nil => simp [digits,encode,L,value,series]
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have e : (L (a::l)).value = C (a:K)+X*(L l).value := by
        simp [L,value,series]
      have d : (C (a:K)+X*(L l).value).divX = (L l).value := by
        ext i;rw [coeff_divX,coeff_add,coeff_X_mul,coeff_C];simp
      rw [e,encode_step,d,ih _ (by simpa using h),coeff_add,coeff_X_mul_zero,add_zero,
        coeff_C_zero,ZMod.val_natCast,digits]

def word (l : List ℕ) (h : l.length ≤ size) : Word :=
  ⟨digits l,(L l).value,words l _ h⟩

theorem save_L (l : List ℕ) (h : l.length ≤ size) : save (L l).value = word l h :=
  Word.ext (words l size h)

theorem compare_to {p : K[X]} {l : List ℕ} (h : l.length ≤ size)
    (hp : p.natDegree < size) (hl : (L l).value.natDegree < size)
    (he : (save p).value = digits l) : p = (L l).value :=
  unique hp hl (by rw [save_L l h];exact Word.ext he)

end SU8.PackedLane
