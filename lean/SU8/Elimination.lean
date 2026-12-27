import SU8.Projection
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
/-! Ascending Sylvester projection, weighted degree and finite root sets.
Use none for the projective point at infinity. -/
open Matrix Polynomial Finset
noncomputable section
namespace SU8.Elimination
variable {R : Type*} [CommRing R] {d e : ℕ}

def row (d : ℕ) (f : ℕ → R) (s j : ℕ) : R :=
  if s ≤ j ∧ j ≤ s + d then f (j-s) else 0

def syl (d e : ℕ) (f g : ℕ → R) : Matrix (Fin (e+d)) (Fin (e+d)) R :=
  Matrix.of fun i j => if i.val < e then row d f i.val j.val else row e g (i.val-e) j.val

def atLine (d : ℕ) (f : ℕ → R) : Option R → R
  | none => f d
  | some x => ∑ k ∈ range (d+1), f k * x^k

theorem row_sum {s n : ℕ} (hn : s+d < n) (f : ℕ → R) (x : R) :
    ∑ j : Fin n, row d f s j.val * x^j.val = atLine d f (some x) * x^s := by
  rw [Fin.sum_univ_eq_sum_range (fun j => row d f s j * x^j),atLine,Finset.sum_mul]
  have he : ∑ j ∈ filter (fun j => s ≤ j ∧ j ≤ s+d) (range n), row d f s j * x^j =
      ∑ j ∈ range n, row d f s j * x^j := by
    apply sum_subset (filter_subset _ _)
    intro i hi h
    simp only [mem_filter,hi,true_and] at h
    simp [row,h]
  rw [← he]
  refine sum_bij' (fun j _ => j-s) (fun k _ => k+s) ?_ ?_ ?_ ?_ ?_
  all_goals intro k hk; simp only [mem_filter,mem_range] at hk ⊢
  · omega
  · omega
  · omega
  · omega
  · have h : s ≤ k ∧ k ≤ s+d := hk.2
    rw [row,if_pos h,mul_assoc,← pow_add,Nat.sub_add_cancel h.1]

variable {K : Type*} [Field K]

theorem common_root (hd : 0 < d) (he : 0 < e) {f g : ℕ → K} (z : Option K)
    (hf : atLine d f z = 0) (hg : atLine e g z = 0) : (syl d e f g).det = 0 := by
  cases z with
  | none =>
    change f d = 0 at hf
    change g e = 0 at hg
    apply det_eq_zero_of_column_eq_zero ⟨e+d-1,by omega⟩
    intro i
    simp only [syl,of_apply,row]
    split_ifs <;> first | rfl | rw [show e+d-1-i.val=d by omega,hf] |
      rw [show e+d-1-(i.val-e)=e by omega,hg]
  | some t =>
    let v : Fin (e+d) → K := fun i => t^i.val
    have hz : (syl d e f g) *ᵥ v = 0 := by
      ext i
      change (∑ j, syl d e f g i j * t^j.val) = 0
      by_cases h : i.val < e
      · simp only [syl,of_apply,h,if_true]
        rw [row_sum (by omega),hf,zero_mul]
      · simp only [syl,of_apply,h,if_false]
        rw [row_sum (by omega),hg,zero_mul]
    by_contra hn
    have k := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hn hz) ⟨0,by omega⟩
    simp [v] at k

def specialize (f : ℕ → K[X]) (t : K) (k : ℕ) := (f k).eval t

theorem specialize_det (d e : ℕ) (f g : ℕ → K[X]) (t : K) :
    (syl d e f g).det.eval t = (syl d e (specialize f t) (specialize g t)).det := by
  change (evalRingHom t) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (evalRingHom t) (syl d e f g i j) = _
  simp only [syl,of_apply,row,specialize]
  split_ifs <;> first | rfl | exact map_zero _

def weighted (d : ℕ) (f : ℕ → K[X]) := ∀ i, i ≤ d → (f i).natDegree ≤ 2*d+2*i

def charge (d e : ℕ) (i : Fin (e+d)) := if i.val < e then 2*d else 4*e

theorem total_charge (d e : ℕ) : ∑ i, charge d e i = 6*d*e := by
  rw [Fin.sum_univ_add]
  simp [charge,Fin.isLt]
  ring

theorem entry_degree {f g : ℕ → K[X]} (hf : weighted d f) (hg : weighted e g)
    (i j : Fin (e+d)) (h : syl d e f g i j ≠ 0) :
    (syl d e f g i j).natDegree + 2*i.val ≤ charge d e i + 2*j.val := by
  simp only [syl,of_apply,row,charge] at h ⊢
  split_ifs at h ⊢ <;> try contradiction
  · have := hf (j.val-i.val) (by omega)
    omega
  · have := hg (j.val-(i.val-e)) (by omega)
    omega


theorem projection_degree {f g : ℕ → K[X]} (hf : weighted d f) (hg : weighted e g) :
    (syl d e f g).det.natDegree ≤ 6*d*e := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h0 : (↑(↑(Equiv.Perm.sign σ) : ℤ) : K[X]) = C (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) :=
    (map_intCast _ _).symm
  rw [h0]
  apply le_trans (natDegree_C_mul_le _ _)
  by_cases h : ∀ i, syl d e f g (σ i) i ≠ 0
  · apply le_trans (natDegree_prod_le _ _)
    have hb := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => entry_degree hf hg (σ i) i (h i))
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun i => 2*i.val),
      Equiv.sum_comp σ (charge d e),total_charge] at hb
    exact Nat.le_of_add_le_add_right hb
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (f := fun i => syl d e f g (σ i) i) (mem_univ i) hi,natDegree_zero]
    omega

def positiveRoots (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter (fun t => 0 < t)

theorem pair_count {p : ℝ[X]} (hp : p ≠ 0)
    (h : ∀ t, 0 < t → p.eval t = 0 → p.eval (-t⁻¹) = 0) :
    2*(positiveRoots p).card ≤ p.natDegree := by
  let S := positiveRoots p
  let invneg : ℝ → ℝ := fun t => -t⁻¹
  have hb (t : ℝ) (ht : t ∈ S) : p.eval t = 0 ∧ 0 < t := by
    simpa [S,positiveRoots,mem_roots hp,IsRoot] using ht
  have hd : Disjoint S (S.image invneg) := by
    rw [disjoint_left]
    intro t ht hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (not_lt_of_ge (le_of_lt (hb _ ht).2)) (neg_neg_of_pos (inv_pos.mpr (hb x hx).2))
  have he : (S.image invneg).card = S.card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ he
    simpa [invneg] using he
  have hs : S ∪ S.image invneg ⊆ p.roots.toFinset := by
    intro t ht
    rw [Multiset.mem_toFinset,mem_roots hp]
    rcases mem_union.mp ht with ha | ha
    · exact (hb t ha).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact h x (hb x hx).2 (hb x hx).1
  have hb' := (card_le_card hs).trans (p.roots.toFinset_card_le.trans (card_roots' p))
  rw [card_union_of_disjoint hd,he,← two_mul] at hb'
  exact hb'

theorem change_variable (d e : ℕ) {f g f' g' : ℕ → K} {a b c : K} (hc : c ≠ 0)
    (hf : ∀ k, k ≤ d → f' k = a * c^k * f k)
    (hg : ∀ k, k ≤ e → g' k = b * c^k * g k) :
    (syl d e f' g').det = (a^e * (b*c^e)^d) * (syl d e f g).det := by
  let v : Fin (e+d) → K := fun i => c^i.val
  let s : Fin (e+d) → K := fun i => if i.val < e then a else b*c^e
  have hs : ∏ i, s i = a^e * (b*c^e)^d := by
    rw [Fin.prod_univ_add]
    simp [s,Fin.isLt]
  have hv : ∏ i, v i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hc)
  have hmat : Matrix.of (fun i j => v i * syl d e f' g' i j) =
      Matrix.of (fun i j => v j * (Matrix.of fun l m => s l * syl d e f g l m) i j) := by
    ext i j
    simp only [syl,of_apply,v,s,row]
    split_ifs <;> try simp only [mul_zero]
    · rw [hf _ (by omega)]
      have hpow : c^i.val * c^(j.val-i.val) = c^j.val := by
        rw [← pow_add]; congr 1; omega
      rw [← hpow]
      ring
    · rw [hg _ (by omega)]
      have hpow : c^i.val * c^(j.val-(i.val-e)) = c^(j.val+e) := by
        rw [← pow_add]; congr 1; omega
      rw [pow_add] at hpow
      linear_combination b * g (j.val - (i.val-e)) * hpow
  have he := congrArg Matrix.det hmat
  rw [det_mul_column,det_mul_row,det_mul_column,hs] at he
  exact mul_left_cancel₀ hv he

def covariance (d : ℕ) (sign : K) (f : ℕ → K[X]) :=
  ∀ t : K, t ≠ 0 → ∀ k, k ≤ d →
    specialize f (-t⁻¹) k = (sign * (t⁻¹)^(2*d)) * (-(t⁻¹)^2)^k * specialize f t k

theorem transform (d e : ℕ) {f g : ℕ → K[X]} {a b : K}
    (hf : covariance d a f) (hg : covariance e b g) {t : K} (ht : t ≠ 0) :
    (syl d e f g).det.eval (-t⁻¹) =
      ((a*(t⁻¹)^(2*d))^e * (b*(t⁻¹)^(2*e)*(-(t⁻¹)^2)^e)^d) * (syl d e f g).det.eval t := by
  rw [specialize_det,specialize_det]
  exact change_variable d e (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero ht))) (hf t ht) (hg t ht)

theorem finite_projection {f g : ℕ → ℝ[X]} (hf : weighted d f) (hg : weighted e g)
    (hn : (syl d e f g).det.eval 0 ≠ 0)
    (h1 : covariance d (-1) f) (h2 : covariance e 1 g) :
    2*(positiveRoots (syl d e f g).det).card ≤ 6*d*e := by
  have hne : (syl d e f g).det ≠ 0 := fun h => hn (by rw [h,eval_zero])
  apply le_trans _ (projection_degree hf hg)
  apply pair_count hne
  intro t ht hz
  rw [transform _ _ h1 h2 ht.ne',hz,mul_zero]

theorem result_count {f g : ℕ → ℝ[X]} (hf : weighted 3 f) (hg : weighted 72 g)
    (hn : (syl 3 72 f g).det.eval 0 ≠ 0)
    (h1 : covariance 3 (-1) f) (h2 : covariance 72 1 g) :
    (positiveRoots (syl 3 72 f g).det).card ≤ 648 := by
  have h := finite_projection hf hg hn h1 h2
  exact Nat.le_of_mul_le_mul_left (show 2*_ ≤ 2*648 from h) (by decide : 0 < 2)


def slice (d : ℕ) (f : ℕ → K) : K[X] :=
  ∑ k ∈ range (d+1), C (f k) * X^k

theorem coeff_slice (d : ℕ) (f : ℕ → K) (j : ℕ) :
    (slice d f).coeff j = if j ≤ d then f j else 0 := by
  simp [slice,finset_sum_coeff,coeff_C_mul_X_pow, Nat.lt_succ_iff]

theorem degree_slice (d : ℕ) (f : ℕ → K) : (slice d f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_slice, if_neg (not_le.mpr hn)]

theorem eval_slice (d : ℕ) (f : ℕ → K) (z : K) :
    (slice d f).eval z = atLine d f (some z) := by
  simp [slice,atLine,eval_finset_sum]

theorem line_coeff {p : K[X]} (h : p.natDegree ≤ d) (t : K) :
    atLine d p.coeff (some t) = p.eval t :=
  (eval_eq_sum_range' (Nat.lt_succ_of_le h) t).symm

theorem no_zero_slice {f : ℕ → K[X]} (hf : weighted d f) (hd : 0 < d)
    (hv : (syl (2*d) (4*d) (f 0).coeff (f d).coeff).det ≠ 0)
    (t : K) : slice d (specialize f t) ≠ 0 := by
  intro h
  have he (i : ℕ) (hi : i ≤ d) : (f i).eval t = 0 := by
    have he' := coeff_slice d (specialize f t) i
    rw [h,coeff_zero,if_pos hi] at he'
    exact he'.symm
  apply hv
  apply common_root (by omega) (by omega) (some t)
  · have hb := hf 0 (Nat.zero_le _)
    rw [line_coeff (by omega),he 0 (Nat.zero_le _)]
  · have hb := hf d le_rfl
    rw [line_coeff (by omega),he d le_rfl]

open Classical in
def projectiveRoots (d : ℕ) (f : ℕ → K) : Finset (Option K) :=
  let s := (slice d f).roots.toFinset.image some
  if f d = 0 then insert none s else s

theorem mem_projective {f : ℕ → K} (h : slice d f ≠ 0) (z : Option K) :
    z ∈ projectiveRoots d f ↔ atLine d f z = 0 := by
  classical
  cases z <;> by_cases he : f d = 0 <;>
    simp [projectiveRoots,he,mem_roots h,IsRoot,eval_slice,atLine]

theorem projective_count {f : ℕ → K} (h : slice d f ≠ 0) :
    (projectiveRoots d f).card ≤ d := by
  classical
  let s := (slice d f).roots.toFinset.image some
  have hs : s.card ≤ (slice d f).natDegree :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have hd := degree_slice d f
  dsimp only [projectiveRoots]
  split_ifs with h0
  · have hl : (slice d f).natDegree ≠ d := by
      intro hc
      apply leadingCoeff_ne_zero.mpr h
      rw [leadingCoeff,hc,coeff_slice,if_pos le_rfl,h0]
    apply le_trans (Finset.card_insert_le _ _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hs (lt_of_le_of_ne hd hl))
  · exact hs.trans hd

theorem hits {f g : ℕ → ℝ[X]} (hd : 0 < d) (he : 0 < e)
    (hf : weighted d f) (hv : (syl (2*d) (4*d) (f 0).coeff (f d).coeff).det ≠ 0)
    (hn : (syl d e f g).det.eval 0 ≠ 0)
    {t : ℝ} (ht : 0 < t) (z : Option ℝ)
    (h0 : atLine d (specialize f t) z = 0)
    (h1 : atLine e (specialize g t) z = 0) :
    t ∈ positiveRoots (syl d e f g).det ∧ z ∈ projectiveRoots d (specialize f t) ∧
    (projectiveRoots d (specialize f t)).card ≤ d := by
  have hb := no_zero_slice hf hd hv t
  refine ⟨?_,(mem_projective hb z).mpr h0,projective_count hb⟩
  have hx : (syl d e f g).det ≠ 0 := fun h => hn (by rw [h,eval_zero])
  rw [positiveRoots,mem_filter,Multiset.mem_toFinset,mem_roots hx,IsRoot,specialize_det]
  exact ⟨common_root hd he z h0 h1,ht⟩

end SU8.Elimination
