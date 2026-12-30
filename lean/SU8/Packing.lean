import SU8.Proxy

/-! A quantitative chart for a packing of SU(8). We leave the last
diagonal coordinate zero. The determinant correction affects only the
last column. Skew-Hermiticity recovers the information in that column. -/
open Matrix SU8.Proxy
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.Packing
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Mat := M 7
def invChart (Y : Mat) : Mat := ↑(cayley_exists Y).unit⁻¹
def embed (Y : Mat) : Mat := correct (lift 1 (invChart Y))

theorem inv_eq (Y : Mat) : (1-H Y)*invChart Y = 1 := (cayley_exists Y).unit.val_inv
theorem bound_inv (Y : Mat) : ‖invChart Y‖ ≤ 1 := cayley_contracts (inv_eq Y)
theorem special_aux {n : ℕ} (Y W : M n) (hw : (1-H Y)*W = 1) :
    good (correct (lift 1 W)) ∧ (correct (lift 1 W)).det = 1 :=
  correct_special (lift_good (by simp [good]) hw)

theorem special (Y : Mat) : good (embed Y) ∧ (embed Y).det = 1 := by
  unfold embed
  exact @special_aux 7 Y (invChart Y) (inv_eq Y)

theorem first_order (Y : Mat) : ‖invChart Y - 1‖ ≤ ‖H Y‖ := by
  have h := inv_eq Y
  rw [Matrix.sub_mul,Matrix.one_mul] at h
  rw [sub_eq_iff_eq_add.mpr (show invChart Y = H Y * invChart Y + 1 from
    (sub_eq_iff_eq_add.mp h).trans (add_comm _ _))]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (bound_inv Y))

theorem inverse_difference (X Y : Mat) :
    invChart X - invChart Y = invChart X * (H X - H Y) * invChart Y := by
  have l := Matrix.mul_eq_one_comm.mp (inv_eq X)
  have r := inv_eq Y
  calc
    _ = invChart X * ((1-H Y)-(1-H X)) * invChart Y := by
      rw [Matrix.mul_sub,l, Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,r,Matrix.mul_one]
    _ = _ := by rw [sub_sub_sub_cancel_left]

theorem quadratic (X Y : Mat) (hx : ‖H X‖ ≤ 1/1024) (hy : ‖H Y‖ ≤ 1/1024) :
    ‖invChart X - invChart Y - (H X - H Y)‖ ≤ (1/512)*‖H X - H Y‖ := by
  let A := invChart X
  let B := invChart Y
  let T := H X - H Y
  have ha : ‖A - 1‖ ≤ 1/1024 := (first_order X).trans hx
  have hb : ‖B - 1‖ ≤ 1/1024 := (first_order Y).trans hy
  rw [inverse_difference]
  change ‖A*T*B-T‖ ≤ (1/512)*‖T‖
  rw [show A*T*B-T = (A-1)*T*B + T*(B-1) by noncomm_ring]
  apply (norm_add_le _ _).trans
  have h : ‖(A-1)*T*B‖ ≤ 1/1024 * ‖T‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (bound_inv Y)).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))))
  have k : ‖T*(B-1)‖ ≤ ‖T‖*(1/1024) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  exact (add_le_add h k).trans_eq (by ring)

theorem column (Y : Mat) (i j : Fin 8) (hj : j ≠ Fin.last 7) :
    embed Y i j = invChart Y i j + invChart Y i j - (1:Mat) i j := by
  rw [embed,correct,lift,Matrix.one_mul,phase,Matrix.mul_diagonal,if_neg hj,mul_one,
    Matrix.sub_apply,Matrix.add_apply]

theorem column_diff (X Y : Mat) (i j : Fin 8) (hj : j ≠ Fin.last 7) :
    ‖(invChart X-invChart Y) i j‖ ≤ ‖embed X-embed Y‖ := by
  have h := op_entry (n:=7) (embed X - embed Y) i j
  rw [Matrix.sub_apply,column _ _ _ hj,column _ _ _ hj,
     show invChart X i j + invChart X i j - (1:Mat) i j -
         (invChart Y i j + invChart Y i j - (1:Mat) i j) =
         (2:ℂ) * (invChart X i j - invChart Y i j) by ring,
     norm_mul,Complex.norm_ofNat] at h
  rw [Matrix.sub_apply]
  linarith [norm_nonneg (invChart X i j - invChart Y i j)]

theorem recovery (X Y : Mat) (hx : ‖H X‖ ≤ 1/1024) (hy : ‖H Y‖ ≤ 1/1024)
    (x : H X (Fin.last 7) (Fin.last 7) = 0) (y : H Y (Fin.last 7) (Fin.last 7) = 0) :
    ‖H X - H Y‖ ≤ 128 * ‖embed X-embed Y‖ := by
  let T := H X - H Y
  let V := invChart X - invChart Y
  let r := ‖embed X-embed Y‖ + (1/512)*‖T‖
  have h (i j : Fin 8) (hj : j ≠ Fin.last 7) : ‖T i j‖ ≤ r := by
    have q := op_entry (n:=7) (V-T) i j
    rw [Matrix.sub_apply] at q
    calc
      _ = ‖V i j - (V i j - T i j)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans
        (add_le_add (column_diff X Y i j hj) (q.trans (quadratic X Y hx hy)))
  have hh (i j : Fin 8) : ‖T i j‖ ≤ r := by
    by_cases a : j = Fin.last 7
    · by_cases b : i = Fin.last 7
      · subst i;subst j
        simp only [T,Matrix.sub_apply,x,y,sub_zero,norm_zero]
        unfold r; positivity
      · have sk : Tᴴ = -T := by rw [show T = H X - H Y from rfl,conjTranspose_sub,skew,skew]; abel
        have e := congrArg (fun A : Mat => A i j) sk
        simp only [conjTranspose_apply,neg_apply] at e
        have g := congrArg norm e
        rw [norm_star,norm_neg] at g
        rw [← g];exact h j i b
    · exact h i j a
  have v := op_of_entries (n:=7) T rfl hh
  change ‖T‖ ≤ _
  unfold r at v
  linarith [norm_nonneg T]

end SU8.Packing
