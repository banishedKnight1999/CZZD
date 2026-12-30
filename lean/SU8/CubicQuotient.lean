import SU8.CubicSylvester

/-! Recover the ordinary multiplication matrix at a specialization
where lambda is nonzero. The vector of each new column is obtained
by multiplying the previous column by the residue class of c. -/
open Matrix Finset SU8.Projection SU8.Elimination
noncomputable section
namespace SU8.CubicColumns
variable {K : Type} [Field K] {m : ℕ} {b : ℕ → K}
set_option maxHeartbeats 1000000

def monic (b : ℕ → K) : Triple K := ⟨b 0/b 3,b 1/b 3,b 2/b 3⟩

def triple (v : V K) : Triple K := ⟨v 0,v 1,v 2⟩

def reducedPower (m : ℕ) (b : ℕ → K) (j : ℕ) :=
  triple (fun i => col m b j i / b 3^(m+2))

theorem next_power (hb : b 3 ≠ 0) {j : ℕ} (hj : j < m+2) :
    reducedPower m b (j+1) = shift (monic b) (reducedPower m b j) := by
  have e : m+2-j = m+2-(j+1)+1 := by omega
  simp only [reducedPower,triple,shift,monic,col,powers,step,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,e,pow_succ (b 3) (m+2-(j+1))]
  have h : b 3^(m+2) ≠ 0 := pow_ne_zero _ hb
  generalize b 3^(m+2) = t at h ⊢
  congr 1 <;> field_simp <;> ring

theorem eval_power (hb : b 3 ≠ 0) {j : ℕ} (hj : j ≤ m+2) {x : K}
    (hx : cubic (monic b) x = 0) : quad (reducedPower m b j) x = x^j := by
  induction j with
  | zero =>
    simp [reducedPower,quad,triple,col,powers,pow_ne_zero _ hb]
  | succ j ih =>
    rw [next_power hb (by omega),shift_eval,ih (by omega),hx,zero_mul,sub_zero,pow_succ,mul_comm]

theorem eval_cubic (hb : b 3 ≠ 0) (x : K) :
    atLine 3 b (some x) = b 3 * cubic (monic b) x := by
  simp only [atLine,sum_range_succ,sum_range_zero,cubic,monic]
  field_simp; ring

def remCol (m : ℕ) (b g : ℕ → K) (j : Fin 3) :=
  triple fun i => (tailBlock m b g i j) / b 3^(m+2)

theorem column (m : ℕ) (b g : ℕ → K) (i j : Fin 3) :
    tailBlock m b g i j / b 3^(m+2) =
      ∑ k ∈ range (m+1), g k * (col m b (k+j.val) i / b 3^(m+2)) := by
  simp only [tailBlock,of_apply,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

theorem col_quad (m : ℕ) (b g : ℕ → K) (j : Fin 3) (x : K) :
    quad (remCol m b g j) x =
      ∑ k ∈ range (m+1), g k * quad (reducedPower m b (k+j.val)) x := by
  simp only [quad,remCol,triple,column,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [reducedPower,triple]
  ring

theorem col_shift (hb : b 3 ≠ 0) (g : ℕ → K) (m : ℕ)
    {i j : Fin 3} (hij : j.val = i.val + 1) :
    remCol m b g j = shift (monic b) (remCol m b g i) := by
  have t (k : ℕ) (hk : k ∈ range (m+1)) :
      reducedPower m b (k+j.val) = shift (monic b) (reducedPower m b (k+i.val)) := by
    have := mem_range.mp hk
    rw [hij,← add_assoc];exact next_power hb (by omega)
  simp only [remCol,triple,shift,column,Finset.mul_sum,← Finset.sum_sub_distrib]
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro k hk
    have a := congrArg Triple.a (t k hk)
    have e := congrArg Triple.b (t k hk)
    have f := congrArg Triple.c (t k hk)
    simp only [reducedPower,triple,shift] at a e f
    first | rw [a] | rw [e] | rw [f]
    ring

theorem matrix_formula (hb : b 3 ≠ 0) (g : ℕ → K) (m : ℕ) :
    (b 3^(m+2))⁻¹ • tailBlock m b g = mult (monic b) (remCol m b g 0) := by
  have t : mult (monic b) (remCol m b g 0) =
      cols (remCol m b g 0) (remCol m b g 1) (remCol m b g 2) := by
    rw [mult,← col_shift hb g m (i:=0) (j:=1) rfl,
        ← col_shift hb g m (i:=1) (j:=2) rfl]
  rw [t]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cols,remCol,triple,div_eq_mul_inv,mul_comm]

theorem reduce_at (hb : b 3 ≠ 0) (m : ℕ) (g : ℕ → K) {x : K}
    (hx : cubic (monic b) x = 0) : quad (remCol m b g 0) x = atLine m g (some x) := by
  rw [col_quad,atLine]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [show k+(0:Fin 3).val=k from rfl,eval_power hb (by omega) hx]

theorem reduction (hb : b 3 ≠ 0) (m : ℕ) (g : ℕ → K)
    (P₀ P₁ q : K → K)
    (h : ∀ x, atLine m g (some x) = P₀ x ^ 2 - q x * P₁ x ^ 2) :
    Reduction (monic b) (remCol m b g 0) P₀ P₁ q := by
  refine ⟨fun x => (atLine m g (some x) - quad (remCol m b g 0) x) / cubic (monic b) x,?_⟩
  intro x
  rw [← h]
  by_cases e : cubic (monic b) x = 0
  · rw [reduce_at hb m g e,e,zero_mul,add_zero]
  · rw [mul_div_cancel₀ _ e,add_sub_cancel]

end SU8.CubicColumns
