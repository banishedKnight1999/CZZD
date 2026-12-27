import SU8.Elimination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! The two common roots in (4.2) force both extremal minors of the
6 by 7 coefficient matrix to vanish, including at infinity. -/
open Matrix Finset SU8.Elimination
noncomputable section
namespace SU8.Minor

variable {K : Type*} [Field K]

def vector : Option K → Fin 7 → K
  | some x => fun j => x^j.val
  | none => fun j => if j.val = 6 then 1 else 0

def rows (f g : ℕ → K) : Matrix (Fin 6) (Fin 7) K :=
  Matrix.of fun i j => row 4 (if i.val < 3 then f else g) (i.val % 3) j.val

def removed (b : Bool) : Fin 7 := if b then 0 else 6

def minor (f g : ℕ → K) (b : Bool) : Matrix (Fin 6) (Fin 6) K :=
  (rows f g).submatrix id (fun j => if b then j.succ else j.castSucc)

theorem nonzero (z : Option K) : vector z ≠ 0 := by
  intro he
  cases z with
  | none => simpa [vector,show (6 : Fin 7).val = 6 by rfl] using congrFun he 6
  | some x => simpa [vector] using congrFun he 0

theorem independent {z w : Option K} (h : z ≠ w) (a b : K)
    (he : a • vector z = b • vector w) : a = 0 := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h6 := congrFun he 6
  cases z <;> cases w
  · exact (h rfl).elim
  · simp [vector] at h0
    rw [← h0,zero_smul] at h6
    simpa [vector,show (6 : Fin 7).val = 6 by rfl] using h6
  · simpa [vector] using h0
  · rename_i x y
    simp [vector] at h0 h1
    rw [← h0] at h1
    exact (mul_eq_zero.mp (show a * (x-y) = 0 by rw [mul_sub,h1,sub_self])).resolve_right
      (sub_ne_zero.mpr (fun heq => h (congrArg some heq)))

theorem root_vector {f g : ℕ → K} (z : Option K)
    (hf : atLine 4 f z = 0) (hg : atLine 4 g z = 0) :
    rows f g *ᵥ vector z = 0 := by
  funext i
  change (∑ j : Fin 7, row 4 (if i.val < 3 then f else g) (i.val % 3) j.val *
    vector z j) = 0
  have he : atLine 4 (if i.val < 3 then f else g) z = 0 := by split <;> assumption
  cases z with
  | some x =>
    simp only [vector]
    rw [row_sum (by omega),he,zero_mul]
  | none =>
    rw [Finset.sum_eq_single (6 : Fin 7)]
    · change (if i.val < 3 then f else g) 4 = 0 at he
      fin_cases i <;> norm_num [Elimination.row,vector,show (6 : Fin 7).val = 6 by rfl] at he ⊢ <;> assumption
    · intro j _ hj
      have hv : j.val ≠ 6 := fun heq => hj (Fin.ext heq)
      simp [vector,hv]
    · simp

theorem kernel_trivial {f g : ℕ → K} {b : Bool} (hd : (minor f g b).det ≠ 0)
    {v : Fin 7 → K} (hv : rows f g *ᵥ v = 0) (hz : v (removed b) = 0) : v = 0 := by
  cases b with
  | true =>
    change v 0 = 0 at hz
    have ht : minor f g true *ᵥ (fun j => v j.succ) = 0 := by
      funext i
      have he := congrFun hv i
      change (∑ j, rows f g i j * v j) = 0 at he
      rw [Fin.sum_univ_succ,hz,mul_zero,zero_add] at he
      exact he
    have hu := Matrix.eq_zero_of_mulVec_eq_zero hd ht
    funext j
    exact Fin.cases hz (fun k => congrFun hu k) j
  | false =>
    change v 6 = 0 at hz
    have ht : minor f g false *ᵥ (fun j => v j.castSucc) = 0 := by
      funext i
      have he := congrFun hv i
      change (∑ j, rows f g i j * v j) = 0 at he
      rw [Fin.sum_univ_castSucc,show Fin.last 6 = 6 by rfl,hz,mul_zero,add_zero] at he
      exact he
    have hu := Matrix.eq_zero_of_mulVec_eq_zero hd ht
    funext j
    exact Fin.lastCases hz (fun k => congrFun hu k) j

theorem vanish {f g : ℕ → K} {z w : Option K} (h : z ≠ w)
    (hf : atLine 4 f z = 0) (hg : atLine 4 g z = 0)
    (hf' : atLine 4 f w = 0) (hg' : atLine 4 g w = 0)
    (b : Bool) : (minor f g b).det = 0 := by
  by_contra hd
  have hz := root_vector z hf hg
  have hw := root_vector w hf' hg'
  let i := removed b
  have he : vector w i • vector z - vector z i • vector w = 0 := by
    apply kernel_trivial hd
    · rw [mulVec_sub,mulVec_smul,mulVec_smul,hz,hw,smul_zero,smul_zero,sub_self]
    · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,i,mul_comm,sub_self]
  have hh := independent h _ _ (sub_eq_zero.mp he)
  exact nonzero w (kernel_trivial hd hw hh)


/-- The two output quartics at coordinate and noncoordinate spinors. -/
def sumForm (F : ℕ → ℕ → K) (z : Option K) (j : ℕ) : K :=
  match z with
  | none => F 0 j + F 4 j
  | some x => (F 0 j + F 4 j)*(x^2+2) + (F 3 j - F 1 j)*x + 2*F 2 j

def diffForm (F : ℕ → ℕ → K) (z : Option K) (j : ℕ) : K :=
  match z with
  | none => F 4 j - F 0 j
  | some x => (F 4 j - F 0 j)*x + F 1 j + F 3 j

def first (F : ℕ → ℕ → K) (t : K) (v : Option K) :=
  atLine 4 (F 0) v + t*atLine 4 (F 1) v + t^2*atLine 4 (F 2) v +
    t^3*atLine 4 (F 3) v + t^4*atLine 4 (F 4) v

def second (F : ℕ → ℕ → K) (t : K) (v : Option K) :=
  t^4*atLine 4 (F 0) v - t^3*atLine 4 (F 1) v + t^2*atLine 4 (F 2) v -
    t*atLine 4 (F 3) v + atLine 4 (F 4) v

open Classical in
def project (t : K) : Option K := if t = 0 then none else some (t - 1/t)

theorem at_sum (F : ℕ → ℕ → K) (z v : Option K) :
    atLine 4 (sumForm F z) v = sumForm (fun i _ => atLine 4 (F i) v) z 0 := by
  cases v with
  | none => rfl
  | some x =>
    cases z <;> simp [atLine,sumForm,Finset.sum_range_succ] <;> ring

theorem at_diff (F : ℕ → ℕ → K) (z v : Option K) :
    atLine 4 (diffForm F z) v = diffForm (fun i _ => atLine 4 (F i) v) z 0 := by
  cases v with
  | none => rfl
  | some x =>
    cases z <;> simp [atLine,diffForm,Finset.sum_range_succ] <;> ring

theorem transform (F : ℕ → ℕ → K) (t : K) (ht : 1+t^2 ≠ 0) (v : Option K)
    (ha : first F t v = 0) (hb : second F t v = 0) :
    atLine 4 (sumForm F (project t)) v = 0 ∧
    atLine 4 (diffForm F (project t)) v = 0 := by
  rw [at_sum,at_diff]
  by_cases h : t = 0
  · subst t
    simp [first,second] at ha hb
    simp [sumForm,diffForm,project,ha,hb]
  · simp only [project,if_neg h,sumForm,diffForm]
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 2 h)
      rw [mul_zero, show (0:K) = first F t v + second F t v by rw [ha,hb,add_zero]]
      unfold first second
      field_simp
      ring
    · apply mul_left_cancel₀ (mul_ne_zero h ht)
      rw [mul_zero, show (0:K) = first F t v - second F t v by rw [ha,hb,sub_zero]]
      unfold first second
      field_simp
      ring

/-- A common input pair implies vanishing of both minors with the projective
output parameter in (4.2). This implication includes t = 0. -/
theorem quartic_minors {F : ℕ → ℕ → K} {t : K} (ht : 1+t^2 ≠ 0)
    {v w : Option K} (hne : v ≠ w)
    (ha : first F t v = 0) (hb : second F t v = 0)
    (hc : first F t w = 0) (hd : second F t w = 0) (b : Bool) :
    (minor (sumForm F (project t)) (diffForm F (project t)) b).det = 0 := by
  have hv := transform F t ht v ha hb
  have hw := transform F t ht w hc hd
  exact vanish hne hv.1 hv.2 hw.1 hw.2 b

theorem exclusion {F : ℕ → ℕ → K} {M : Bool → ℕ → K}
    (he : ∀ z b, atLine 9 (M b) z = (minor (sumForm F z) (diffForm F z) b).det)
    (hr : (syl 9 9 (M true) (M false)).det ≠ 0)
    {t : K} (ht : 1+t^2 ≠ 0)
    {v w : Option K} (ha : first F t v = 0) (hb : second F t v = 0)
    (hc : first F t w = 0) (hd : second F t w = 0) : v = w := by
  by_contra hh
  apply hr
  apply common_root (by decide) (by decide) (project t)
  · rw [he]
    exact quartic_minors ht hh ha hb hc hd _
  · rw [he]
    exact quartic_minors ht hh ha hb hc hd _



open Polynomial

def wt (i : Fin 6) := if i.val < 3 then 2 else 1

/-- Evaluation and the top coefficient of a determinant with different
prescribed degrees in the rows. Zero leading entries are allowed. -/
theorem top_product {ι : Type*} (s : Finset ι) (f : ι → K[X]) (d : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,prod_insert ha,coeff_mul_add_eq_of_natDegree_le (h a),ih]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h i)

theorem eval_det {A : Matrix (Fin 6) (Fin 6) K[X]}
    (h : ∀ i j, (A i j).natDegree ≤ wt i) (z : Option K) :
    atLine 9 A.det.coeff z = (Matrix.of fun i j => atLine (wt i) (A i j).coeff z).det := by
  have hw (σ : Equiv.Perm (Fin 6)) : ∑ i, wt (σ i) = 9 := by
    rw [Equiv.sum_comp σ wt]
    decide
  have hd : A.det.natDegree ≤ 9 := by
    rw [Matrix.det_apply']
    apply natDegree_sum_le_of_forall_le
    intro σ _
    rw [← map_intCast (C : K →+* K[X])]
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_sum
      (fun i _ => h (σ i) i)).trans (hw σ).le)
  cases z with
  | some t =>
    rw [line_coeff hd]
    change (evalRingHom t) A.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact (line_coeff (h i j) t).symm
  | none =>
    rw [atLine,Matrix.det_apply',Matrix.det_apply',finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← map_intCast (C : K →+* K[X]),coeff_C_mul,← hw σ,
      top_product _ _ (fun i => wt (σ i)) (fun i => h (σ i) i)]
    rfl


def ps (F : ℕ → ℕ → K) (j : ℕ) : K[X] :=
  C (2*(F 0 j+F 4 j)+2*F 2 j) + C (F 3 j-F 1 j)*X^1 + C (F 0 j+F 4 j)*X^2

def pd (F : ℕ → ℕ → K) (j : ℕ) : K[X] :=
  C (F 1 j+F 3 j) + C (F 4 j-F 0 j)*X^1

def table (F : ℕ → ℕ → K) (b : Bool) : Matrix (Fin 6) (Fin 6) K[X] :=
  Matrix.of fun i j => Elimination.row 4 (if i.val < 3 then ps F else pd F)
    (i.val % 3) (if b then j.succ else j.castSucc).val

theorem ps_deg (F : ℕ → ℕ → K) (j : ℕ) : (ps F j).natDegree ≤ 2 := by
  unfold ps
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]; decide
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem pd_deg (F : ℕ → ℕ → K) (j : ℕ) : (pd F j).natDegree ≤ 1 := by
  unfold pd
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem ps_at (F : ℕ → ℕ → K) (j : ℕ) (z : Option K) :
    atLine 2 (ps F j).coeff z = sumForm F z j := by
  cases z with
  | none => rw [atLine,ps,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]; simp [sumForm]
  | some x =>
    rw [line_coeff (ps_deg _ _)]
    simp [ps,sumForm]
    ring

theorem pd_at (F : ℕ → ℕ → K) (j : ℕ) (z : Option K) :
    atLine 1 (pd F j).coeff z = diffForm F z j := by
  cases z with
  | none => simp [atLine,pd,coeff_add,coeff_C_mul_X_pow,diffForm]
  | some x =>
    rw [line_coeff (pd_deg _ _)]
    simp [pd,diffForm]
    ring

theorem table_at (F : ℕ → ℕ → K) (z : Option K) (b : Bool) :
    atLine 9 (table F b).det.coeff z =
      (minor (sumForm F z) (diffForm F z) b).det := by
  have hd (i j : Fin 6) : (table F b i j).natDegree ≤ wt i := by
    simp only [table,of_apply,Elimination.row,wt]
    split_ifs <;> first | exact ps_deg _ _ | exact pd_deg _ _ | simp
  have hz (n : ℕ) : atLine n (0 : K[X]).coeff z = 0 := by
    cases z <;> simp [atLine]
  rw [eval_det hd]
  congr 1
  ext i j
  simp only [table,of_apply,minor,submatrix_apply,rows,id_eq,Elimination.row,wt]
  split_ifs <;> first | exact ps_at _ _ _ | exact pd_at _ _ _ | exact hz _

end SU8.Minor
