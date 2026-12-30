import SU8.ReducedTransfer

/-! Real-root selection from the residue transfer. Only the input
physical solution needs a nonzero denominator. All roots of the
reduced polynomial avoid that denominator by the residue certificate. -/
open Polynomial SU8.ResidueData SU8.PaperCertificate SU8.IntegralTransfer
open SU8.Algorithm
noncomputable section
namespace SU8.ReducedTransfer
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

abbrev inc := algebraMap ℚ ℝ
def realData (d : Data ℚ) : Data ℝ :=
  ⟨d.P.map inc,d.A.map inc,d.Q.map inc,d.E.map inc⟩
def Source.real (s : Source) := realData s.data

theorem real_factors {d : Data ℚ} (h : Factors d) : Factors (realData d) := by
  have a := Polynomial.map_dvd inc h.first
  have b := Polynomial.map_dvd inc h.second
  simp only [denominator,Polynomial.map_mul,Polynomial.map_pow] at a b
  refine ⟨?_,?_,?_,?_,a,b⟩ <;>
    simp only [realData,natDegree_map,h.degP,h.degA,h.degQ,h.degE]

theorem real_reduced (d : Data ℚ) : reduced (realData d) = (reduced d).map inc := by
  simp only [realData,reduced,denominator,Polynomial.map_div,Polynomial.map_mul,Polynomial.map_pow]

theorem real_coprime {d : Data ℚ} {v : ℚ[X]}
    (h : IsCoprime (reduced d) (derivative (reduced d) * v)) :
    IsCoprime (reduced (realData d)) (derivative (reduced (realData d)) * v.map inc) := by
  rw [real_reduced,derivative_map,← Polynomial.map_mul]
  exact h.map (Polynomial.mapRingHom inc)

variable {s : Source}

theorem Agrees.valid (h : Agrees s) (o : s.orders) :
    IsCoprime (reduced s.real) (derivative (reduced s.real)) ∧
    IsCoprime (reduced s.real) s.real.A ∧
    IsCoprime (reduced s.real) (denominator s.real) := by
  have ha := real_coprime (h.regular o)
  have hr := h.coprime o (s.q*s.e) (by
    rw [h.product,checked_quotient,← Residue.Code.eval_der]
    exact coprime_S_d_S.mul_right coprime_S_R)
  rw [Polynomial.map_mul] at hr
  have hh := (real_coprime hr).of_mul_right_right
  rw [Polynomial.map_mul] at hh
  exact ⟨ha.of_mul_right_left,ha.of_mul_right_right,
    hh.of_mul_right_left.pow_right.mul_right hh.of_mul_right_right.pow_right⟩

theorem Agrees.roots (h : Agrees s) (o : s.orders) {z : ℝ} :
    eval z (reduced s.real) = 0 ↔
      eval z s.real.P = 0 ∧ eval z (denominator s.real) ≠ 0 := by
  obtain ⟨_,ha,hq⟩ := h.valid o
  have f : Factors s.real := real_factors (h.factors o)
  exact ⟨fun hz => ⟨(root_iff f ha (no_common_zero hq hz)).mp hz,no_common_zero hq hz⟩,
    fun ⟨hp,hd⟩ => (root_iff f ha hd).mpr hp⟩

theorem Agrees.choose (h : Agrees s) (o : s.orders) (passes : ℝ → Prop)
    (hex : ∃ t, eval t s.real.P = 0 ∧ eval t (denominator s.real) ≠ 0 ∧ passes t) :
    (rootsOf s.real).card ≤ 294 ∧
    ∃ z : ℝ, eval z (reduced s.real) = 0 ∧ passes z ∧
      eval z (derivative (reduced s.real)) ≠ 0 ∧ eval z s.real.A ≠ 0 ∧
      eval z s.real.P = 0 ∧ eval z (denominator s.real) ≠ 0 ∧
      ∀ y, eval y (reduced s.real) = 0 → passes y → z ≤ y := by
  classical
  have hf : Factors s.real := real_factors (h.factors o)
  have mem (x : ℝ) : x ∈ accepted s.real passes ↔ eval x (reduced s.real) = 0 ∧ passes x := by
    unfold accepted rootsOf
    rw [Finset.mem_filter,Multiset.mem_toFinset,Polynomial.mem_roots (reduced_nonzero hf)]
    rfl
  obtain ⟨t,ht,hd,hp⟩ := hex
  let a := accepted s.real passes
  have he : a.Nonempty := ⟨t,(mem t).mpr ⟨(h.roots o).mpr ⟨ht,hd⟩,hp⟩⟩
  obtain ⟨hz,htest⟩ := (mem _).mp (a.min'_mem he)
  obtain ⟨hs,ha,_⟩ := h.valid o
  obtain ⟨p,d⟩ := (h.roots o).mp hz
  exact ⟨root_count hf,a.min' he,hz,htest,no_common_zero hs hz,no_common_zero ha hz,p,d,
    fun y hy ht' => a.min'_le y ((mem y).mpr ⟨hy,ht'⟩)⟩

end SU8.ReducedTransfer
