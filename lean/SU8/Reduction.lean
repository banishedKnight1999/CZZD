import SU8.FixedProxy

/-!
# Degree reduction of the ascending-row Sylvester determinant

The quotient is removed by determinant-one row operations. Each unit of
padding in the second degree contributes (-1)^d times the first leading
coefficient. This fixes the sign even when one of the two degrees is odd.
-/
noncomputable section
namespace SU8.Reduction
open Matrix Polynomial Finset SU8.Elimination SU8.FixedProxy
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {k : Type} [Field k] {d e m : ℕ}

/-- The extra dimension parameter permits expansion along the last column
without casting the types of the deleted rows and columns. -/
def frame (n d e : ℕ) (f g : ℕ → k) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j =>
    if i.val < e then row d f i.val j.val else row e g (i.val-e) j.val

def cut (d e : ℕ) : Fin (e+d+1) := ⟨e,by omega⟩

theorem trim_frame (d e : ℕ) (f g : ℕ → k) (hg : g (e+1) = 0) :
    (frame (e+d+1) d (e+1) f g).submatrix
      (cut d e).succAbove (Fin.last (e+d)).succAbove = syl d e f g := by
  ext i j
  rw [submatrix_apply,Fin.succAbove_last_apply]
  by_cases hi : i.val < e
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < cut d e from hi)]
    simp only [frame,syl,of_apply,Fin.coe_castSucc,if_pos hi,if_pos (Nat.lt_succ_of_lt hi)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (show cut d e ≤ i.castSucc from le_of_not_gt hi)]
    simp only [frame,syl,of_apply,Fin.val_succ,Fin.coe_castSucc,Nat.succ_lt_succ_iff,
      if_neg hi,Nat.add_sub_add_right]
    simp only [Elimination.row]
    split_ifs <;> first | rfl | omega | rw [show j.val - (i.val-e) = e+1 by omega,hg]

theorem last_sparse (d e : ℕ) (f g : ℕ → k) (hg : g (e+1) = 0)
    (i : Fin (e+d+1)) (hi : i ≠ cut d e) :
    frame (e+d+1) d (e+1) f g i (Fin.last (e+d)) = 0 := by
  have hne : i.val ≠ e := fun he => hi (Fin.ext he)
  simp only [frame,of_apply,Elimination.row,Fin.val_last]
  split_ifs <;> first | rfl | omega |
    rw [show e+d-(i.val-(e+1)) = e+1 by omega,hg]

theorem pad_step (d e : ℕ) (f g : ℕ → k) (hg : g (e+1) = 0) :
    (syl d (e+1) f g).det = ((-1)^d * f d) * (syl d e f g).det := by
  change (frame (e+1+d) d (e+1) f g).det = _
  rw [Nat.succ_add,Matrix.det_succ_column _ (Fin.last (e+d)),Finset.sum_eq_single (cut d e)]
  · have hc : frame (e+d+1) d (e+1) f g (cut d e) (Fin.last (e+d)) = f d := by
      simp [frame,cut,Elimination.row]
      intro h; have : e+d < e := h; omega
    rw [hc,trim_frame d e f g hg]
    have he : (cut d e).val + (Fin.last (e+d)).val = 2*e + d := by
      simp only [cut,Fin.val_last]; omega
    rw [he,pow_add,pow_mul,neg_one_sq,one_pow,one_mul]
  · intro i _ hi
    rw [last_sparse d e f g hg i hi,mul_zero,zero_mul]
  · simp

theorem padding (d m h : ℕ) (f : ℕ → k) (r : k[X]) (hr : r.natDegree ≤ m) :
    (syl d (m+h) f r.coeff).det =
      ((-1)^d * f d)^h * (syl d m f r.coeff).det := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc,pad_step d (m+h) f r.coeff
      (coeff_eq_zero_of_natDegree_lt (by omega)),ih,pow_succ']
    simp only [mul_assoc]



theorem unpack_poly {p : k[X]} (hp : p.natDegree < e) :
    pack (fun i : Fin e => p.coeff i.val) = p := by
  ext j
  by_cases hj : j < e
  · exact pack_coeff (fun i : Fin e => p.coeff i.val) ⟨j,hj⟩
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega)]
    by_cases h : pack (fun i : Fin e => p.coeff i.val) = 0
    · rw [h,coeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (pack_lt h) (not_lt.mp hj))

theorem row_coeff (p : k[X]) (h : p.natDegree ≤ d) (s j : ℕ) :
    row d p.coeff s j = (X^s * p).coeff j := by
  rw [Elimination.row,coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega |
      rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j-s by omega)]

def lower (d e : ℕ) (q : k[X]) : Matrix (Fin (e+d)) (Fin (e+d)) k :=
  Matrix.of fun i j =>
    if e ≤ i.val ∧ j.val < e then (X ^ (i.val-e) * q).coeff j.val else 0

theorem det_lower (d e : ℕ) (q : k[X]) : (1 + lower d e q).det = 1 := by
  have hl : (1+lower d e q).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    have h0 : ¬(e ≤ i.val ∧ j.val < e) := by omega
    simp [lower,one_apply,ne_of_lt hij,h0]
  rw [Matrix.det_of_lowerTriangular _ hl]
  apply Finset.prod_eq_one
  intro i _
  simp [lower,show ¬(e ≤ i.val ∧ i.val < e) by omega]

theorem lower_prod (p q r : k[X]) (hp : p.natDegree ≤ d)
    (hq : q.natDegree + d ≤ e) (i j : Fin (e+d)) :
    (lower d e q * syl d e p.coeff r.coeff) i j =
      if e ≤ i.val then (X ^ (i.val-e) * q * p).coeff j.val else 0 := by
  rw [Matrix.mul_apply,Fin.sum_univ_add]
  by_cases hi : e ≤ i.val
  · have hs : (X ^ (i.val-e) * q).natDegree < e :=
      natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
    have he := pack_product (fun l : Fin e => (X ^ (i.val-e) * q).coeff l.val) p hp j.val
    rw [unpack_poly hs] at he
    simp [lower,hi,syl,he]
  · simp [lower,hi]

theorem quotient_change (p q r : k[X]) (hp : p.natDegree ≤ d)
    (hq : q.natDegree + d ≤ e) (hr : r.natDegree ≤ e) :
    (1 + lower d e q) * syl d e p.coeff r.coeff = syl d e p.coeff (p*q + r).coeff := by
  have hsum : (p*q+r).natDegree ≤ e :=
    natDegree_add_le _ _ |>.trans (max_le (natDegree_mul_le.trans (by omega)) hr)
  rw [add_mul,one_mul]
  ext i j
  rw [add_apply,lower_prod p q r hp hq]
  by_cases hi : i.val < e
  · simp [syl,hi,not_le.mpr hi]
  · simp only [syl,of_apply,if_neg hi,if_pos (not_lt.mp hi),
      row_coeff r hr,row_coeff (p*q+r) hsum]
    rw [mul_add,coeff_add,mul_comm p q,← mul_assoc,add_comm]

theorem remove_quotient (p q r : k[X]) (hp : p.natDegree ≤ d)
    (hq : q.natDegree + d ≤ e) (hr : r.natDegree ≤ e) :
    (syl d e p.coeff (p*q + r).coeff).det = (syl d e p.coeff r.coeff).det := by
  rw [← quotient_change _ _ _ hp hq hr, Matrix.det_mul,det_lower,one_mul]

theorem reduce (d m h : ℕ) (p q r g : k[X]) (hp : p.natDegree ≤ d)
    (hq : q.natDegree + d ≤ m+h) (hr : r.natDegree ≤ m) (hg : g = p*q + r) :
    (syl d (m+h) p.coeff g.coeff).det =
      ((-1)^d * p.coeff d)^h * (syl d m p.coeff r.coeff).det := by
  rw [hg,remove_quotient _ _ _ hp hq (by omega),padding _ _ _ _ _ hr]



open SU8.Residue SU8.Residue.Code SU8.ResidueData

theorem row_list (a : List ℕ) (ha : (L a).value.natDegree ≤ d) (s j : ℕ) :
    rowCoeff a s j = row d (L a).value.coeff s j := by
  rw [row_coeff _ ha,coeff_X_pow_mul',rowCoeff]
  have hc (n : ℕ) : (L a).value.coeff n = (a[n]?.getD 0 : ℕ) := by
    simp [L,Code.value,coeff_map,Code.series_coeff]
  rw [hc]

theorem list_det (d e : ℕ) (a b : List ℕ)
    (ha : (L a).value.natDegree ≤ d) (hb : (L b).value.natDegree ≤ e) :
    (syl d e (L a).value.coeff (L b).value.coeff).det = (ascSylvester d e a b).det := by
  have h : ascSylvester d e a b =
      frame (d+e) d e (L a).value.coeff (L b).value.coeff := by
    ext i j
    simp only [ascSylvester,frame,of_apply,row_list a ha,row_list b hb]
  rw [h, Nat.add_comm d e]
  rfl

theorem division_A9 :
    (L Zinf).value = (L Binf).value * (L quot_inf).value + (L R2).value := by
  rw [remainder_A9,← Code.eval_mul]
  exact Polynomial.map_add _

theorem leading_Binf : (L Binf).value.coeff 3 = 349 := by
  rw [← Binf_profile.1,← leadingCoeff,Binf_profile.2]
  norm_num

theorem remainder_order_five :
    (syl 3 2 (L Binf).value.coeff (L R2).value.coeff).det = 247 :=
  (list_det 3 2 Binf R2 Binf_profile.1.le R2_profile.1.le).trans remainderRes

def projectionDet (d n : ℕ) (p g : k[X]) := (syl d n p.coeff g.coeff).det

theorem evaluate_reduction (d m h n : ℕ) (hn : n = m+h) (p q r g : k[X])
    (hp : p.natDegree ≤ d) (hq : q.natDegree + d ≤ n)
    (hr : r.natDegree ≤ m) (hg : g = p*q + r)
    (x y z : k) (hx : p.coeff d = x) (hy : (syl d m p.coeff r.coeff).det = y)
    (hz : ((-1)^d * x)^h * y = z) :
    projectionDet d n p g = z := by
  unfold projectionDet
  subst n
  apply (reduce d m h p q r g hp hq hr hg).trans
  rw [hx,hy,hz]

/-- The sign correction is +1 for degree drop 72 - 2. -/
theorem projection_order_75 :
    projectionDet 3 72 (L Binf).value (L Zinf).value = 649 :=
  evaluate_reduction 3 2 70 72 rfl (L Binf).value (L quot_inf).value (L R2).value (L Zinf).value
    Binf_profile.1.le (Nat.add_le_add_right quot_inf_profile.1.le 3) R2_profile.1.le division_A9
    349 247 649 leading_Binf remainder_order_five (by decide +kernel)

def listResult (d e : ℕ) (a b : List ℕ) := (ascSylvester d e a b).det

theorem agreement (d e : ℕ) (a b : List ℕ)
    (ha : (L a).value.natDegree ≤ d) (hb : (L b).value.natDegree ≤ e) :
    projectionDet d e (L a).value (L b).value = listResult d e a b :=
  list_det d e a b ha hb

theorem projection_ascending :
    listResult 3 72 Binf Zinf = (349 : K)^70 * 247 :=
  (agreement 3 72 Binf Zinf Binf_profile.1.le Zinf_profile.1.le).symm.trans
    (projection_order_75.trans (by decide +kernel))

theorem order_eighteen_K :
    projectionDet 9 9 (L M0).value (L M6).value = 26 :=
  (agreement 9 9 M0 M6 M0_profile.1.le M6_profile.1.le).trans singularity

theorem order_eighteen_B :
    projectionDet 6 12 (L be).value (L bh).value = 994 :=
  (agreement 6 12 be bh be_profile.1.le bh_profile.1.le).trans vertical

def splitResult (d e : ℕ) (f g : ℕ → SU8.FixedProxy.S) := low (syl d e f g).det

theorem split_eval {d e : ℕ} {f g : ℕ → SU8.FixedProxy.S}
    {p q : K[X]} {a : K} (hf : low ∘ f = p.coeff) (hg : low ∘ g = q.coeff)
    (ha : projectionDet d e p q = a) (hne : a ≠ 0) :
    splitResult d e f g = a ∧ passes d e f g := by
  have h : low (syl d e f g).det = a := by
    rw [map_syl,hf,hg]
    exact ha
  refine ⟨h,?_⟩
  unfold passes
  rw [← map_syl]
  exact transfer (h ▸ hne)

theorem reduced_testP {f g : ℕ → SU8.FixedProxy.S} (hf : low ∘ f = (L Binf).value.coeff)
    (hg : low ∘ g = (L Zinf).value.coeff) :
    splitResult 3 72 f g = 649 ∧ passes 3 72 f g :=
  split_eval hf hg projection_order_75 (by decide +kernel)



theorem euclidean_remainder (p q r g : k[X]) (hr : r.natDegree < p.natDegree)
    (hg : g = p * q + r) : g % p = r := by
  have hm := Polynomial.natDegree_mod_lt g (q:=p) (by omega)
  have he := EuclideanDomain.div_add_mod g p
  have hd : p ∣ g % p - r := by
    refine ⟨q - g / p,?_⟩
    rw [mul_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm,he,hg]
  by_contra h
  have ha := natDegree_le_of_dvd hd (sub_ne_zero.mpr h)
  have hb := natDegree_sub_le (g % p) r
  exact (not_le.mpr (max_lt hm hr)) (ha.trans hb)

theorem remainder_mod_A9 :
    (L Zinf).value % (L Binf).value = (L R2).value :=
  euclidean_remainder _ _ _ _ (by rw [R2_profile.1,Binf_profile.1]; decide) division_A9

/-- Euclidean reduction without a precomputed quotient. The padded
remainder may have any degree no larger than m, including the zero polynomial. -/
theorem reduce_mod (d m h : ℕ) (p g : k[X])
    (hp : p.natDegree = d) (dp : 0 < d) (hd : d ≤ m+h)
    (hg : g.natDegree ≤ m+h) (hr : (g % p).natDegree ≤ m) :
    projectionDet d (m+h) p g =
      ((-1)^d * p.coeff d)^h * projectionDet d m p (g % p) := by
  have he := EuclideanDomain.div_add_mod g p
  have hq : (g/p).natDegree + d ≤ m+h := by
    by_cases hz : g / p = 0
    · simpa [hz] using hd
    have hn : p ≠ 0 := fun h0 => by simp [h0] at hp; omega
    rw [Nat.add_comm, ← hp, ← natDegree_mul hn hz,
      show p * (g / p) = g - g % p from eq_sub_of_add_eq he]
    exact (natDegree_sub_le _ _).trans (max_le hg (by omega))
  exact reduce d m h p (g/p) (g%p) g hp.le hq hr he.symm

theorem projection_formula :
    projectionDet 3 72 (L Binf).value (L Zinf).value =
      (349:K)^70 * projectionDet 3 2 (L Binf).value (L R2).value := by
  rw [projection_order_75]
  have h : projectionDet 3 2 (L Binf).value (L R2).value = 247 := remainder_order_five
  rw [h]
  decide +kernel

end SU8.Reduction

