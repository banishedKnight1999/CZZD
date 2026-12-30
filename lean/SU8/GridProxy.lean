import SU8.PaperInput
import SU8.PaperSigns
import SU8.TransferK

/-! C.1. The algorithm consumes the same rounded matrix in the
congruence step and the final verifier. The greedy signs and every
integer in the proxy are functions of the finite input alone. -/
open Matrix SU8.Proxy SU8.Encoding SU8.FixedProxy
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.GridProxy
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000
variable {n : ℕ}

theorem round_after (p : ℕ) (X Y : Mat F n) (R U : M n) (hn : n = 7)
    (h : ‖R-U‖ ≤ 134 / Budget.grid p) : ‖roundMatrix p X Y R - U‖ < 1 / 2^(p+36) := by
  have a : ‖roundMatrix p X Y R-R‖ ≤ 64*(1 / Budget.grid p) := by
    apply op_of_entries _ hn
    intro i j
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [sub_apply,Complex.sub_re,Complex.sub_im,roundMatrix,of_apply,rounded]
    refine (add_le_add (congrRound_error _ _ _) (congrRound_error _ _ _)).trans ?_
    have := Budget.grid_pos p
    simp only [one_div,mul_inv]
    exact le_of_eq (by ring)
  have k : 64*(1 / Budget.grid p) + 134 / Budget.grid p < 1 / (2:ℝ)^(p+36) := by
    unfold Budget.grid
    rw [pow_add,pow_add]
    simp only [one_div,mul_inv,div_eq_mul_inv]
    linarith [show 0 < ((2:ℝ)^p)⁻¹ by positivity]
  exact (norm_sub_le_norm_sub_add_norm_sub _ R _).trans_lt ((add_le_add a h).trans_lt k)

theorem denom_after (p : ℕ) (X Y : Mat F n) (R U : M n) (s : Fin (n+1) → Bool)
    (hn : n = 7) (u : good U) (h : ‖roundMatrix p X Y R-U‖ < 1/2^(p+36)) :
    (denomG p (chartG p X Y R s) : ℝ) < 2^(32*p+1792) := by
  let B := chartG p X Y R s
  let C := roundMatrix p X Y R
  let D := signs ℂ s
  let S := (2:ℂ)^(p+54)
  have c : ‖C-U‖ < 1/2^(p+36) := h
  have k : 1 / (2:ℝ)^(p+36) ≤ 1/2 := by
    have t : 1 ≤ (2:ℝ)^p := one_le_pow₀ (by norm_num)
    rw [pow_add]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have v : ‖C‖ ≤ 3/2 := by
    have t := norm_sub_norm_le C U
    rw [norm_good u] at t
    linarith
  have r : ‖1+D*C‖ ≤ 5/2 := by
    have b := norm_add_le (1:M n) (D*C)
    rw [norm_one] at b
    have q : ‖D*C‖ ≤ ‖C‖ := left_contraction (signs_good s) _
    linarith
  have b : ‖emb.mapMatrix B‖ ≤ (5/2)*‖S‖ := by
    rw [chartG_complex,norm_smul,mul_comm (5/2:ℝ)]
    exact mul_le_mul_of_nonneg_left r (norm_nonneg _)
  have a := X_norm_bound (S:=S) (norm_pos_iff.mpr (by unfold S; norm_num)) b
  let L := polyX S (emb.mapMatrix B) (emb.mapMatrix B)ᴴ
  have t : ‖L.det‖^2 ≤ (12 * ‖S‖^2)^16 := by
    have k₁ := (det_bound L).trans (pow_le_pow_left₀ (norm_nonneg _) a.le (n+1))
    have k₂ := pow_le_pow_left₀ (norm_nonneg _) k₁ 2
    rw [←pow_mul,show (n+1)*2=16 by omega] at k₂
    exact k₂
  have eq : (denomG p B : ℝ) = ‖L.det‖^2 := by
    unfold denomG
    rw [GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]
    change ‖emb _‖ ^ 2 = _
    rw [RingHom.map_det,map_X,map_pow,map_ofNat,emb_dagger]
  rw [eq]
  apply t.trans_lt
  have sn : ‖S‖ = (2:ℝ)^(p+54) := by simp [S]
  rw [sn]
  exact denominator_budget p

theorem approx (p : ℕ) (C U : M n) (hn : n = 7)
    (u : good U) (du : U.det = 1) (c : ‖C-U‖ < 1/2^(p+36))
    (s : Fin (n+1) → Bool) (hd : 1 ≤ ‖(1+signs ℂ s*C).det‖) :
    let D := signs ℂ s
    let V := correct (project D C)
    IsUnit (1+D*C) ∧ good V ∧ V.det = 1 ∧ frobenius (V-U) < Budget.eta p / 4096 := by
  let D := signs ℂ s
  let V := correct (project D C)
  have δ : 1 / (2:ℝ)^(p+36) < 1 / 512 := by
    have k : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
    rw [pow_add]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  obtain ⟨a,_,_,_,g,b⟩ := regular_chart C U D hn u (signs_good s) (signs_sq s) (c.trans δ) hd
  obtain ⟨v,w⟩ := correct_special g
  refine ⟨a,v,w,?_⟩
  have t : ‖V-U‖ ≤ 9*‖project D C-U‖ := by
    have k := correct_error u g du
    rwa [show (n:ℝ)+2 = 9 by rw [hn]; norm_num] at k
  have f : 8 * (9 * (512 * (1 / (2:ℝ)^(p+36)))) < Budget.eta p / 4096 := by
    unfold Budget.eta
    rw [pow_add]
    simp only [one_div,mul_inv,div_eq_mul_inv]
    linarith [show 0 < ((2:ℝ)^p)⁻¹ by positivity]
  change frobenius (V-U) < _
  linarith [frob_op (V-U) hn]

theorem bound (p : ℕ) (X Y : Mat F n) (R U : M n) (hn : n = 7)
    (u : good U) (du : U.det = 1) (h : ‖R-U‖ ≤ 134 / Budget.grid p)
    (xy : Yᵀ*X=1) (dx : X.det=1) (dy : Y.det=1)
    (prod : (∏ s : Fin (n+1) → Bool, (1+signs F s*X).det) = 553) :
    let C := roundMatrix p X Y R
    let s := PaperSigns.select C
    let B := chartG p X Y R s
    regulated p (correct (project (signs ℂ s) C)) U X Y (numerG p s B) (denomG p B) := by
  let C := roundMatrix p X Y R
  let s := PaperSigns.select C
  have c := round_after p X Y R U hn h
  obtain ⟨hc,g,d,f⟩ := approx p C U hn u du c s (PaperSigns.guaranteed C)
  let B := chartG p X Y R s
  have v := chart_from_product X prod s
  obtain ⟨nn,m⟩ := split_result p X Y R s xy dx v
  have nd : denomG p B ≠ 0 := fun e => nn (by rw [show denomG p (chartG p X Y R s) = 0 from e,Int.cast_zero])
  have pos : 0 < denomG p B := lt_of_le_of_ne (GaussianInt.norm_nonneg _) (Ne.symm nd)
  have z := complex_result p X Y R s hc
  exact ⟨⟨g,d⟩,f,pos,denom_after p X Y R U s hn u c,z,
    numerator_bound pos z g,nn,m,split_second p X Y R s xy dy v⟩

theorem package (p : ℕ) (X Y : Mat F n) (R U : M n) (hn : n = 7)
    (u : certified U) (h : ‖R-U‖ ≤ 134 / Budget.grid p) (v : Presented X Y) :
    let C := roundMatrix p X Y R
    let s := PaperSigns.select C
    let B := chartG p X Y R s
    regulated p (correct (project (signs ℂ s) C)) U X Y (numerG p s B) (denomG p B) :=
  bound p X Y R U hn u.1 u.2 h v.xy v.dx v.dy (Anchor.as_prod X v.prod)

def sign (p : ℕ) (R : M 7) := PaperSigns.select (roundMatrix p X₀ Y₀ (inputGrid p R))
def B (p : ℕ) (R : M 7) := chartG p X₀ Y₀ (inputGrid p R) (sign p R)
def N (p : ℕ) (R : M 7) := numerG p (sign p R) (B p R)
def d (p : ℕ) (R : M 7) := denomG p (B p R)
def V (p : ℕ) (R : M 7) :=
  correct (project (signs ℂ (sign p R)) (roundMatrix p X₀ Y₀ (inputGrid p R)))

theorem valid (p : ℕ) (R U : M 7) (u : certified U) (h : ‖R-U‖ ≤ 1/2^(p+37)) :
    regulated p (V p R) U X₀ Y₀ (N p R) (d p R) ∧
    Nonempty (Twin (V p R) X₀ Y₀) ∧ Physical.Regular (TransferK.blocks (V p R)) := by
  have r : regulated p (V p R) U X₀ Y₀ (N p R) (d p R) :=
    package p X₀ Y₀ (inputGrid p R) U rfl u (input_budget p R U h).1 anchor_ready
  have g := r.1.1
  refine ⟨r,?_⟩
  obtain ⟨_,_,_,_,z,_,k,x,y⟩ := r
  obtain ⟨m⟩ := twin_exists z k x y
  exact ⟨⟨m⟩,TransferK.regular_proxy m g⟩

end SU8.GridProxy
