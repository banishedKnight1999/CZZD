import SU8.CubicAt

/-! Appendix C.2. Form the squared equation before specializing z. -/
open Polynomial Finset SU8.Elimination
noncomputable section
namespace SU8.PaperTests
set_option maxHeartbeats 360000
set_option maxRecDepth 12000

abbrev Coeff := ℕ → ℝ[X]

def pack (d : ℕ) (f : Coeff) : (ℝ[X])[X] :=
  ∑ i ∈ range (d+1), C (f i) * X^i

theorem pack_degree (d : ℕ) (f : Coeff) : (pack d f).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have h := mem_range.mp hi
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

def along (d : ℕ) (f : Coeff) (z x : ℝ) := atLine d (specialize f z) (some x)

theorem pack_value (d : ℕ) (f : Coeff) (z x : ℝ) :
    eval₂RingHom (evalRingHom z) x (pack d f) = along d f z x := by
  have h (y : (ℝ[X])[X]) : eval₂RingHom (evalRingHom z) x y = eval₂ (evalRingHom z) x y := rfl
  simp only [pack,map_sum,map_mul,map_pow]
  simp only [h,eval₂_C,eval₂_X]
  rfl

structure Equations where
  b : Coeff
  p₀ : Coeff
  p₁ : Coeff
  q : Coeff

variable (a : Equations)
def marker := pack 36 a.p₀ ^ 2 - pack 4 a.q * pack 34 a.p₁ ^ 2
def g : Coeff := (marker a).coeff

theorem marker_degree : (marker a).natDegree ≤ 72 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (pack_degree 36 _)))
    ((natDegree_mul_le).trans (Nat.add_le_add (pack_degree 4 _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (pack_degree 34 _)))))

theorem marker_value (z x : ℝ) : along 72 (g a) z x =
    along 36 a.p₀ z x ^ 2 - along 4 a.q z x * along 34 a.p₁ z x ^ 2 := by
  have h : along 72 (g a) z x = eval₂RingHom (evalRingHom z) x (marker a) := by
    change _ = eval₂ (evalRingHom z) x (marker a)
    rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (marker_degree a))]
    rfl
  rw [h,marker,map_sub,map_pow,map_mul,map_pow,pack_value,pack_value,pack_value]

def raw := (syl 3 72 a.b (g a)).det
def tOne := (syl 3 34 a.b a.p₁).det

def Pair (z : ℝ) := ∃ x ρ : ℝ, 0 < ρ ∧ along 3 a.b z x = 0 ∧
  ρ^2 = along 4 a.q z x ∧ along 36 a.p₀ z x + ρ * along 34 a.p₁ z x = 0

theorem collision {m : ℕ} (hm : 0 < m) (b w : Coeff) (z x : ℝ)
    (hb : along 3 b z x = 0) (hw : along m w z x = 0) :
    eval z (syl 3 m b w).det = 0 :=
  (specialize_det 3 m b w z).trans (common_root (d:=3) (e:=m)
    (f:=specialize b z) (g:=specialize w z) (by decide) hm (some x) hb hw)

theorem hits {z : ℝ} (h : Pair a z) : eval z (raw a) = 0 := by
  obtain ⟨x,ρ,_,hb,hq,hp⟩ := h
  refine collision (m:=72) (by decide) a.b (g a) z x hb ?_
  change along 72 (g a) z x = 0
  rw [marker_value,← hq,eq_neg_of_add_eq_zero_left hp,neg_sq,mul_pow,sub_self]

end SU8.PaperTests
