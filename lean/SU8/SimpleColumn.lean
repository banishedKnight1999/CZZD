import SU8.BranchOrder
import Mathlib.LinearAlgebra.Matrix.Block

/-! Two distinct finite common roots give two independent
columns of the Sylvester kernel. The determinant then vanishes
to order at least two. -/
open Matrix Polynomial SU8.Elimination SU8.BranchSeries SU8.BranchFiber
open SU8.BranchResultant
noncomputable section
namespace SU8.SimpleColumn
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

def powers (x : ℂ) : Fin (4+3) → ℂ := fun j => x^j.val

def columns (x y : ℂ) : Matrix (Fin (4+3)) (Fin (4+3)) ℂ := fun i j =>
  if j = 0 then powers x i else if j = 1 then powers y i-powers x i
  else if i = j then 1 else 0

theorem columns_det {x y : ℂ} (h : x ≠ y) : (columns x y).det ≠ 0 := by
  have tr : (columns x y).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    have hj : j ≠ 0 := by intro e;subst j;exact (Fin.not_lt_zero i) hij
    by_cases e : j = 1
    · have hi : i = 0 := by apply Fin.ext;rw [e] at hij;change i.val < 1 at hij;change i.val = 0;omega
      simp [columns,powers,hi,e]
    · simp [columns,hj,e,hij.ne]
  rw [det_of_lowerTriangular _ tr]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  by_cases e : i = 0
  · simp [columns,e,powers]
  by_cases f : i = 1
  · simp [columns,f,powers,sub_ne_zero.mpr h.symm]
  simp [columns,e,f]

theorem two {R : Type} [CommRing R] {x : R} {A B : Matrix (Fin (4+3)) (Fin (4+3)) R}
    (u : IsUnit B.det)
    (h : ∀ i, x ∣ (A*B) i 0) (k : ∀ i, x ∣ (A*B) i 1) :
    x^2 ∣ A.det := by
  rw [← u.dvd_mul_right,← Matrix.det_mul,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,sq]
  exact mul_dvd_mul (h _) (dvd_mul_of_dvd_left (k _) _)

theorem two_syl {R : Type} [CommRing R] {x : R} {p q : R[X]}
    {B : Matrix (Fin (4+3)) (Fin (4+3)) R} (u : IsUnit B.det)
    (h : ∀ i, x ∣ (syl 3 4 p.coeff q.coeff * B) i 0)
    (k : ∀ i, x ∣ (syl 3 4 p.coeff q.coeff * B) i 1) :
    x^2 ∣ proj 3 4 p q := by
  unfold proj
  exact two (A:=syl 3 4 p.coeff q.coeff) (x:=x) u h k

variable {b g : B} {z x y : ℂ}

theorem kernel (hb : b.natDegree ≤ 3) (hg : g.natDegree ≤ 4)
    (e : value b z x = 0) (k : value g z x = 0) :
    syl 3 4 (face b z).coeff (face g z).coeff *ᵥ powers x = 0 := by
  have h₁ : (face b z).natDegree ≤ 3 := natDegree_map_le.trans hb
  have h₂ : (face g z).natDegree ≤ 4 := natDegree_map_le.trans hg
  funext i
  simp only [mulVec,dotProduct,powers,syl,of_apply,Pi.zero_apply]
  split_ifs with hi
  · rw [BranchResultant.column h₁ x (by omega),show eval x (face b z) = 0 from e,zero_mul]
  · rw [BranchResultant.column h₂ x (by omega),show eval x (face g z) = 0 from k,zero_mul]

theorem unique (hb : b.natDegree ≤ 3) (hg : g.natDegree ≤ 4)
    (hs : (proj 3 4 b g).Separable) (a : value b z x = 0) (e : value g z x = 0)
    (a' : value b z y = 0) (e' : value g z y = 0) : x = y := by
  by_contra h
  let M : Matrix (Fin (4+3)) (Fin (4+3)) S := syl 3 4 (b.map (along z t)).coeff (g.map (along z t)).coeff
  let B : Matrix (Fin (4+3)) (Fin (4+3)) S := c.mapMatrix (columns x y)
  have hw : at0 t = 0 := PowerSeries.constantCoeff_X
  have m : at0.mapMatrix M = syl 3 4 (face b z).coeff (face g z).coeff := by
    ext i j
    rw [← face_map b z hw,← face_map g z hw]
    simp only [M,syl,of_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Elimination.row,coeff_map,
      apply_ite at0,map_zero]
  have k : at0.mapMatrix B = columns x y := by
    ext i j;exact PowerSeries.constantCoeff_C _
  have u : IsUnit B.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (at0 B.det)
    rw [RingHom.map_det,k]
    exact isUnit_iff_ne_zero.mpr (columns_det h)
  have j : at0.mapMatrix (M*B) = (at0.mapMatrix M)*columns x y := by rw [map_mul,k]
  have v₀ : ∀ i, columns x y i 0 = powers x i := fun _ => if_pos rfl
  have v₁ : ∀ i, columns x y i 1 = (powers y-powers x) i := by
    intro i;simp [columns]
  have pd : t^2 ∣ along z t (proj 3 4 b g) := by
    rw [proj_map]
    refine two_syl (B:=B) (x:=t) u ?_ ?_
    · intro i
      apply PowerSeries.X_dvd_iff.mpr
      change (at0.mapMatrix (M*B)) i 0 = _
      rw [j,m,mul_apply]
      simp only [v₀]
      exact congrFun (kernel hb hg a e) i
    · intro i
      apply PowerSeries.X_dvd_iff.mpr
      change (at0.mapMatrix (M*B)) i 1 = _
      rw [j,m,mul_apply]
      simp only [v₁]
      have hsub : syl 3 4 (face b z).coeff (face g z).coeff *ᵥ
          (powers y-powers x) = 0 := by
        rw [mulVec_sub,kernel hb hg a' e',kernel hb hg a e,sub_self]
      exact congrFun hsub i
  have l := order_le_of_dvd pd
  rw [along_order hs.ne_zero z hw,PowerSeries.order_X_pow,PowerSeries.order_X,mul_one] at l
  have hh := rootMultiplicity_le_one_of_separable hs z
  have ll : 2 ≤ (proj 3 4 b g).rootMultiplicity z := by exact_mod_cast l
  omega

end SU8.SimpleColumn
