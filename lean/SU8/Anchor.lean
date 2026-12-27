import SU8.Proxy
import SU8.Residue

/-!
The two simultaneous finite-field charts of §5.
A binary tree of scalar Schur complements shares every eliminated sign prefix.
Its certificate consists exclusively of elements of the residue field.
-/
namespace SU8.Anchor
open Matrix SU8.Residue
open scoped Matrix
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}

def sgn (b : Bool) : K := if b then 1 else -1
def chart (A : Mat n) (s : Fin n → Bool) : Mat n :=
  1 + diagonal (fun i => sgn (s i)) * A

noncomputable def charts (A : Mat n) : K :=
  ∏ s : Fin n → Bool, (chart A s).det

def lower (v : Fin n → K) : Mat (n+1) :=
  Matrix.of fun i j => Fin.cases (if j = 0 then 1 else 0)
    (fun k => if j = 0 then v k else if k.succ = j then 1 else 0) i

theorem lower_det (v : Fin n → K) : (lower v).det = 1 := by
  have h : (lower v).BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    have hne := ne_of_lt hij
    have h0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
    cases i using Fin.cases <;> simp [lower,h0,hne]
  rw [Matrix.det_of_lowerTriangular _ h]
  apply Finset.prod_eq_one
  intro i _
  cases i using Fin.cases <;> simp [lower]

theorem lower_mul_zero (v : Fin n → K) (A : Mat (n+1)) (j) :
    (lower v * A) 0 j = A 0 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [lower]

theorem lower_mul_succ (v : Fin n → K) (A : Mat (n+1)) (i j) :
    (lower v * A) i.succ j = v i * A 0 j + A i.succ j := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [lower]

theorem schur (A : Mat (n+1)) (B : Mat n) (b : Bool) (r : K)
    (hr : r * (1 + sgn b * A 0 0) = sgn b)
    (hb : ∀ i j : Fin n, B i j + r * A i.succ 0 * A 0 j.succ = A i.succ j.succ)
    (s : Fin n → Bool) :
    (chart A (Fin.cons b s)).det = (1 + sgn b * A 0 0) * (chart B s).det := by
  let v := fun i : Fin n => -(sgn (s i) * A i.succ 0 * (r * sgn b))
  let M := chart A (Fin.cons b s)
  have hb2 : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
  have hv (i : Fin n) : (lower v * M) i.succ 0 = 0 := by
    rw [lower_mul_succ]
    simp only [M,chart,add_apply,one_apply,diagonal_mul,Fin.cons_zero,Fin.cons_succ,
      Fin.succ_ne_zero,if_false,if_true,zero_add,v]
    have he : r * sgn b * (1 + sgn b * A 0 0) = 1 := by
      rw [mul_right_comm,hr,hb2]
    rw [neg_mul,mul_assoc _ (r * sgn b),he,mul_one,neg_add_cancel]
  have hu : (lower v * M).submatrix Fin.succ Fin.succ = chart B s := by
    ext i j
    rw [submatrix_apply, lower_mul_succ]
    simp only [M,chart,add_apply,one_apply,diagonal_mul,Fin.cons_zero,Fin.cons_succ,
      Ne.symm (Fin.succ_ne_zero _),if_false,zero_add,v,Fin.succ_inj]
    rw [← hb i j]
    calc
      _ = (if i = j then (1:K) else 0) + sgn (s i) * B i j +
          sgn (s i) * r * A i.succ 0 * A 0 j.succ * (1 - sgn b * sgn b) := by ring
      _ = _ := by rw [hb2,sub_self,mul_zero,add_zero]
  have hd : (lower v * M).det = M.det := by rw [det_mul,lower_det,one_mul]
  change M.det = _
  rw [← hd,det_succ_column_zero,Fin.sum_univ_succ]
  simp only [hv,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    Fin.succAbove_zero,hu,Fin.val_zero,pow_zero,one_mul,lower_mul_zero]
  simp [M,chart,diagonal_mul]


def branch (A : Mat (n+1)) (B : Mat n) (b : Bool) (r : K) : Bool :=
  decide (r * (1 + sgn b * A 0 0) = sgn b) &&
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (B i j + r * A i.succ 0 * A 0 j.succ = A i.succ j.succ)

theorem branch_prod {A : Mat (n+1)} {B : Mat n} {b : Bool} {r : K}
    (h : branch A B b r = true) :
    (∏ s : Fin n → Bool, (chart A (Fin.cons b s)).det) =
      (1 + sgn b * A 0 0)^(2^n) * charts B := by
  simp only [branch,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    forall_const,decide_eq_true_eq] at h
  simp only [schur A B b r h.1 h.2, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, charts]

theorem split_prod (A : Mat (n+1)) :
    charts A = (∏ s : Fin n → Bool, (chart A (Fin.cons true s)).det) *
               (∏ s : Fin n → Bool, (chart A (Fin.cons false s)).det) := by
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n+1) → Bool) :=
    Fin.consEquiv (fun _ => Bool)
  unfold charts
  rw [← Fintype.prod_equiv e (fun a => (chart A (Fin.cons a.1 a.2)).det)
      (fun s => (chart A s).det) (fun _ => rfl), Fintype.prod_prod_type, Fintype.prod_bool]

theorem step (A : Mat (n+1)) {B C : Mat n} (r t : K) {x y z : K}
    (bx : charts B = x) (cy : charts C = y)
    (hb : branch A B true r = true) (hc : branch A C false t = true)
    (hz : ((1 + sgn true * A 0 0)^(2^n) * x) *
    ((1 + sgn false * A 0 0)^(2^n) * y) = z) : charts A = z := by
  rw [split_prod, branch_prod hb,branch_prod hc,bx,cy,hz]

theorem empty : charts (0 : Mat 0) = 1 := by simp [charts,det_isEmpty]

def rowcheck (A B C : Mat n) (i : Fin n) : Bool :=
  (List.finRange n).all fun j =>
    decide (C i j = (List.ofFn fun k => A i k * B k j).sum)

theorem mul_check (A B C : Mat n) (h : ∀ i, rowcheck A B C i = true) : A * B = C := by
  simp only [rowcheck,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq] at h
  ext i j
  rw [h i j,Matrix.mul_apply,List.sum_ofFn]

theorem as_prod (A : Mat (n+1)) (h : charts A = 553) :
    (∏ s : Fin (n+1) → Bool, (1 + Proxy.signs K s * A).det) = 553 := by
  unfold charts chart sgn at h
  exact h

theorem both_signs (X Y : Mat (n+1)) (xy : Yᵀ * X = 1) (c : charts X = 553)
    (s : Fin (n+1) → Bool) :
    IsUnit (1 + Proxy.signs K s * X) ∧ IsUnit (1 + Proxy.signs K s * Y) := by
  have vx := Proxy.chart_from_product X (as_prod X c) s
  refine ⟨vx, ?_⟩
  have t : Xᵀ * Y = 1 := by rw [← transpose_transpose Y,← transpose_mul,xy,transpose_one]
  have eq : (Proxy.signs K s * X)ᵀ * (Proxy.signs K s * Y) = 1 := by
    rw [transpose_mul,Proxy.sign_transpose,mul_assoc,← mul_assoc (Proxy.signs K s),
      Proxy.signs_sq,one_mul,t]
  have u : IsUnit ((1 + Proxy.signs K s * X)ᵀ) := by
    rw [isUnit_iff_isUnit_det,det_transpose]
    exact (isUnit_iff_isUnit_det _).mp vx
  rw [show 1 + Proxy.signs K s * Y = (1 + Proxy.signs K s * X)ᵀ * (Proxy.signs K s * Y) by
      rw [transpose_add,transpose_one,add_mul,one_mul,eq,add_comm (1 : Mat (n+1))]]
  exact u.mul (Matrix.isUnit_of_left_inverse eq)



/-- The vectors of (A.1)-(A.2), read at either square root of -1. -/
def vector (k : K) : Fin 4 → Fin 8 → K :=
  ![![-k,-k,1,k,-k,-k,k,-k], ![k,-1,-1,k,-1,1,k,-1],
    ![k,1,1,k,-k,1,k,-k], ![k,-1,-k,-k,k,1,1,1]]

/-- 757 is the inverse of 4. The dual vector uses the opposite residue. -/
def reflect (k : K) (a : Fin 4) : Mat 8 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 757 * vector k a i * vector (-k) a j

def anchor (k : K) : Mat 8 :=
  reflect k 3 * (reflect k 2 * (reflect k 1 * reflect k 0))

theorem scalars : (4:K)*757 = 1 ∧ (469:K)^2 = -1 ∧ (192:K)*247 = 1 := by
  decide +kernel

end SU8.Anchor

