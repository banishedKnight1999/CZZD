import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Kronecker
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open Matrix
open scoped Kronecker ComplexConjugate

/-!
# Special unitarity of decoded words

The ambient type T indexes the three computational bits in wire order.
Su2 factors and diagonal phases are defined as actual complex matrices.
The alphabet is wider than the prescribed fixed-depth architecture. Its
closure proof is independent of reachability and of any precision bound.
-/
noncomputable section
namespace SU8.Word

abbrev B := Fin 2
abbrev P := B × B
abbrev T := B × P
abbrev Gate := Matrix T T ℂ
abbrev SU (ι : Type) [Fintype ι] [DecidableEq ι] := specialUnitaryGroup ι ℂ

theorem dim : Fintype.card T = 8 := by simp [T, P, B]

def spin (a b : ℂ) : Matrix B B ℂ := !![a, b; -star b, star a]

theorem spin_su {a b : ℂ} (h : star a * a + star b * b = 1) :
    spin a b ∈ SU B := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first | ring1 | (simp only [Complex.star_def] at h; convert h using 1; ring)
  · rw [Matrix.det_fin_two]
    simp only [spin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    convert h using 1
    ring

/-- The convention wI+i(xX+yY+zZ) of the manuscript. -/
def quat (w x y z : ℝ) : Matrix B B ℂ :=
  spin ((w:ℂ) + z * Complex.I) ((y:ℂ) + x * Complex.I)

theorem quat_su (w x y z : ℝ) (h : w^2+x^2+y^2+z^2 = 1) :
    quat w x y z ∈ SU B := by
  apply spin_su
  apply Complex.ext
  · simp [Complex.star_def]
    convert h using 1
    ring
  · simp [Complex.star_def]
    ring

def fixedG := quat (1/2) (-1/2) (-1/2) (1/2)

theorem fixedG_su : fixedG ∈ SU B := by
  apply quat_su
  norm_num

theorem tensor_su {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {A : Matrix ι ι ℂ} {D : Matrix κ κ ℂ}
    (ha : A ∈ SU ι) (hd : D ∈ SU κ) : A ⊗ₖ D ∈ SU (ι × κ) := by
  have ht : (A ⊗ₖ D)ᴴ = Aᴴ ⊗ₖ Dᴴ := by
    ext i j
    simp only [conjTranspose_apply, kroneckerMap_apply, StarMul.star_mul]
    rw [mul_comm]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose] at ha hd ⊢
  rw [ht, ← mul_kronecker_mul, ha.1, hd.1, one_kronecker_one, det_kronecker,
    ha.2, hd.2, one_pow, one_pow, one_mul]
  exact ⟨rfl,rfl⟩

def pick (z : ℂ) (b : B) := if b = 0 then z else star z
def phases (e : T ≃ P × B) (z : P → ℂ) : Gate :=
  diagonal (fun i => pick (z (e i).1) (e i).2)

/- Four arbitrary unit phases paired with their complex conjugates, in
    any computational order. -/
set_option maxRecDepth 8000 in
theorem phases_su (e : T ≃ P × B) (z : P → ℂ) (hz : ∀ a, star (z a) * z a = 1) :
    phases e z ∈ SU T := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose]
  unfold phases
  constructor
  · rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    apply Eq.trans _ (diagonal_one (n:=T) (α:=ℂ))
    apply congrArg (fun d : T → ℂ => diagonal d)
    funext i
    change star (pick _ _) * pick _ _ = 1
    unfold pick
    split
    · apply hz
    · rw [star_star, mul_comm, hz]
  · rw [det_diagonal, Fintype.prod_equiv e _ (fun p => pick (z p.1) p.2) (by intro; rfl),
        Fintype.prod_prod_type]
    apply Finset.prod_eq_one
    intro i _
    rw [Fin.prod_univ_two]
    change z i * star (z i) = 1
    rw [mul_comm, hz]

end SU8.Word

namespace SU8.Word

/-- Separate the free first bit from bits two and three. -/
def outer : T ≃ P × B := Equiv.prodComm B P

/-- The fixed compensated coupling (10.2a). -/
def fixedC : Gate :=
  diagonal fun t => if t.2.1 = 0 then 1 else if t.1 = 0 then -Complex.I else Complex.I

theorem fixedC_su : fixedC ∈ SU T := by
  let v : P → ℂ := fun s => if s.1 = 0 then 1 else -Complex.I
  have h : fixedC = phases outer v := by
    unfold fixedC phases
    apply congrArg (fun d : T → ℂ => diagonal d)
    funext t
    simp [outer, v, pick, Complex.star_def]
    split_ifs <;> simp_all
  rw [h]
  apply phases_su
  intro a
  unfold v
  split <;> simp [Complex.star_def, Complex.I_mul_I]

/-- The alternative scalar sign is itself a valid eight-dimensional gate. -/
theorem minus_su : (-1 : Gate) ∈ SU T := by
  have h : phases outer (fun _ => -1) = -1 := by
    unfold phases
    ext i j
    by_cases e : i = j
    · subst j
      simp [pick, Complex.star_def]
    · simp [diagonal_apply_ne _ e, Matrix.one_apply, e]
  rw [← h]
  exact phases_su _ _ (by simp)

/-- The index of each phase pair is formed by the last two bits. Its
    remaining coordinate records whether the first two bits disagree. -/
def parity : T ≃ P × B where
  toFun t := (t.2, t.1 + t.2.1)
  invFun t := (t.2 - t.1.1, t.1)
  left_inv t := by simp
  right_inv t := by simp

theorem bitParity : ∀ i j : B, i + j = 0 ↔ i = j := by decide +kernel

/-- The ZZ diagonal is c + i s on equal bits and c - i s on unequal
    bits; a basis permutation puts any chosen pair first. -/
def zz (p : T ≃ T) (c s : ℝ) : Gate :=
  diagonal fun t => if (p t).1 = (p t).2.1 then (c:ℂ) + s * Complex.I
                     else (c:ℂ) - s * Complex.I

theorem zz_su (p : T ≃ T) (c s : ℝ) (h : c^2+s^2 = 1) :
    zz p c s ∈ SU T := by
  let z : ℂ := (c:ℂ) + s * Complex.I
  have he : zz p c s = phases (p.trans parity) (fun _ => z) := by
    unfold zz phases
    apply congrArg (fun d : T → ℂ => diagonal d)
    funext i
    simp [parity, pick, bitParity, z, Complex.star_def, sub_eq_add_neg]
  rw [he]
  apply phases_su
  intro _
  apply Complex.ext
  · simp [z, Complex.star_def]
    convert h using 1
    ring
  · simp [z, Complex.star_def]
    ring

structure SpinData where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  unit : w^2 + x^2 + y^2 + z^2 = 1

def spinGate (q : SpinData) := quat q.w q.x q.y q.z

theorem spinGate_su (q : SpinData) : spinGate q ∈ SU B :=
  quat_su _ _ _ _ q.unit

inductive Letter
  | locals (q₁ q₂ q₃ : SpinData)
  | edge (p : T ≃ T) (c s : ℝ) (unit : c^2 + s^2 = 1)
  | compensation
  | minus

def eval : Letter → Gate
  | .locals a b c => spinGate a ⊗ₖ (spinGate b ⊗ₖ spinGate c)
  | .edge p c s _ => zz p c s
  | .compensation => fixedC
  | .minus => -1

set_option maxRecDepth 8000 in
theorem letter_su (l : Letter) : eval l ∈ SU T := by
  cases l with
  | locals a b c =>
    rw [eval]
    have hbc := tensor_su (spinGate_su b) (spinGate_su c)
    have habc := tensor_su (spinGate_su a) hbc
    simp only [T, P, B] at habc ⊢
    exact habc
  | edge p c s h => exact zz_su p c s h
  | compensation => exact fixedC_su
  | minus => exact minus_su

/-- Time order: the first letter is the rightmost matrix. -/
def word : List Letter → Gate
  | [] => 1
  | g :: gs => word gs * eval g

theorem word_su (gs : List Letter) : word gs ∈ specialUnitaryGroup T ℂ := by
  induction gs with
  | nil => exact (SU T).one_mem
  | cons g gs ih => exact (SU T).mul_mem ih (letter_su g)

theorem word_identities (gs : List Letter) :
    (word gs)ᴴ * word gs = 1 ∧ (word gs).det = 1 := by
  have h := word_su gs
  rwa [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff', star_eq_conjTranspose] at h

end SU8.Word
