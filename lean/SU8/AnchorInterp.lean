import SU8.AnchorK
import Mathlib.LinearAlgebra.Lagrange
namespace SU8.AnchorK
open SU8.Residue SU8.Residue.Code SU8.ResidueData

open Polynomial

theorem grid_unique {n : ℕ} (hn : n ≤ 1009) (f g : K[X])
    (hf : f.natDegree < n) (hg : g.natDegree < n)
    (he : ∀ i : Fin n, f.eval (i.val : K) = g.eval (i.val : K)) : f = g := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq
    (v:=fun i : Fin n => (i.val : K)) Finset.univ
  · intro i _ j _ hij
    have h := congrArg ZMod.val hij
    change (i.val : K).val = (j.val : K).val at h
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hn),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hn)] at h
    exact Fin.ext h
  · rw [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hf)
  · rw [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hg)
  · exact fun i _ => he i

theorem minor_M0 (p : K[X]) (hd : p.natDegree ≤ 9)
    (he : ∀ z : K, p.eval z = (minor coeffs z true).det) :
    p = (L M0).value := by
  apply grid_unique (n:=10) (by decide) _ _ (by omega) (by rw [M0_profile.1];decide)
  intro i
  rw [he,grid_M0 i]

theorem minor_M6 (p : K[X]) (hd : p.natDegree ≤ 9)
    (he : ∀ z : K, p.eval z = (minor coeffs z false).det) :
    p = (L M6).value := by
  apply grid_unique (n:=10) (by decide) _ _ (by omega) (by rw [M6_profile.1];decide)
  intro i
  rw [he,grid_M6 i]


noncomputable def quartic (a : Fin 5 → K) : K[X] := ∑ j, C (a j) * X ^ j.val

theorem quartic_degree (a : Fin 5 → K) : (quartic a).natDegree < 5 := by
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem quartic_coeff (a : Fin 5 → K) (i : Fin 5) : (quartic a).coeff i.val = a i := by
  simp [quartic,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj]

theorem quartic_unique {a b : Fin 5 → K}
    (he : ∀ x : Fin 5, (∑ j, a j * (x.val : K)^j.val) = ∑ j, b j * (x.val : K)^j.val) :
    a = b := by
  have h : quartic a = quartic b := by
    apply grid_unique (n:=5) (by decide) _ _ (quartic_degree a) (quartic_degree b)
    intro i
    change evalRingHom (i.val:K) (quartic a) = evalRingHom (i.val:K) (quartic b)
    rw [quartic,quartic,map_sum,map_sum]
    simpa only [coe_evalRingHom,Polynomial.eval_mul,eval_C,
      Polynomial.eval_pow,eval_X] using he i
  funext i
  rw [← quartic_coeff a i,h,quartic_coeff]

theorem unique_block_coefficients (F : Mat 5)
    (hf : ∀ x y : K, (block V x y).det = peval F x y) : F = coeffs := by
  have h (x : Fin 5) :
      (fun i : Fin 5 => ∑ j, F i j * (x.val:K)^j.val) =
      (fun i : Fin 5 => ∑ j, coeffs i j * (x.val:K)^j.val) := by
    apply quartic_unique
    intro y
    have hh := block_grid x y
    rw [hf,peval_sum,peval_sum] at hh
    simpa only [mul_comm] using hh
  ext i j
  have hr : F i = coeffs i := quartic_unique (fun x => congrFun (h x) i)
  exact congrFun hr j


/-- Uniqueness for any presentation of the quartics and homogeneous
degree-nine minors satisfying the defining determinant identities. -/
theorem singular_minors (F : Mat 5) (p q : K[X])
    (hf : ∀ x y : K, (block V x y).det = peval F x y)
    (dp : p.natDegree ≤ 9) (dq : q.natDegree ≤ 9)
    (hp : ∀ z : K, p.eval z = (minor F z true).det)
    (hq : ∀ z : K, q.eval z = (minor F z false).det) :
    p = (L M0).value ∧ q = (L M6).value ∧ IsCoprime p q := by
  rw [unique_block_coefficients _ hf] at hp hq
  have h0 := minor_M0 _ dp hp
  have h6 := minor_M6 _ dq hq
  refine ⟨h0,h6,?_⟩
  rw [h0,h6]
  exact coprime_M0_M6

end SU8.AnchorK

