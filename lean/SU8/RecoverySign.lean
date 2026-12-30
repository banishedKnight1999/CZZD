import SU8.PaperTests

/-! Clear the adjugate denominator in the sign of -P₀/P₁.
The total exponent is 70, so a negative denominator preserves the sign. -/
open Polynomial Finset SU8.CubicColumns SU8.Compiler SU8.Projection
open SU8.Algorithm SU8.ReducedTransfer
noncomputable section
namespace SU8.PaperTests
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def homogeneous (d : ℕ) (f : Coeff) (A B : ℝ[X]) :=
  ∑ i ∈ range (d+1), f i * A^i * B^(d-i)

theorem homogeneous_eval {z : ℝ} (d : ℕ) (f : Coeff) (A B : ℝ[X]) (hb : B.eval z ≠ 0) :
    (homogeneous d f A B).eval z =
      along d f z (A.eval z / B.eval z) * B.eval z ^ d := by
  rw [homogeneous,eval_finset_sum,along,Elimination.atLine,sum_mul]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [eval_mul,eval_pow,Elimination.specialize,div_pow]
  rw [show eval z B ^ d = eval z B ^ i * eval z B ^ (d-i) by
    rw [← pow_add,Nat.add_sub_of_le h]]
  field_simp
  ring

def item (a : Equations) (i : Fin 3) := (tailBlock 72 a.b (g a)).adjugate 2 i

def residual (a : Equations) :=
  -homogeneous 36 a.p₀ (item a 1) (item a 0) * homogeneous 34 a.p₁ (item a 1) (item a 0)

variable {a : Equations} {V : SU8.Proxy.M 7} {s : Source} {z c : ℝ}

theorem adj (a : Equations) (c z : ℝ) (h : eval z (a.b 3) ≠ 0) (i : Fin 3) :
    (mult (test a c z).p (test a c z).r).adjugate 2 i =
      eval z (normalizer 72 a.b z ^ 2) * (item a i).eval z := by
  change (mult (monic (Elimination.specialize a.b z))
    (remCol 72 (Elimination.specialize a.b z) (Elimination.specialize (g a) z) 0)).adjugate 2 i = _
  rw [← atRoot_eval 72 a.b (g a) z h,← RingHom.map_adjugate,atRoot,
    Matrix.adjugate_smul,Fintype.card_fin]
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    map_mul,item]
  rfl

theorem ratio (a : Equations) (c z : ℝ) (h : eval z (a.b 3) ≠ 0)
    (hu : (mult (test a c z).p (test a c z).r).adjugate 2 0 ≠ 0) :
    (item a 0).eval z ≠ 0 ∧ lift (test a c z).p (test a c z).r =
      (item a 1).eval z / (item a 0).eval z := by
  rw [adj a c z h] at hu
  rw [lift,adj a c z h,adj a c z h]
  exact ⟨right_ne_zero_of_mul hu,mul_div_mul_left _ _ (left_ne_zero_of_mul hu)⟩

theorem positivity_iff (u v b : ℝ) (hb : b ≠ 0) :
    0 < -u / v ↔ 0 < -(u*b^36) * (v*b^34) := by
  have t : 0 < b^70 := Even.pow_pos (by decide : Even 70) hb
  rw [show -(u*b^36) * (v*b^34) = (-u*v)*b^70 by ring,
    mul_pos_iff_of_pos_right t,div_pos_iff,mul_pos_iff]

theorem accepts (h : Agrees s) (m : s.branches) (a₀ : Coherent a s c)
    (hz : z ∈ queue s) (fr : PhysicalRoot V z ↔ Pair a z) :
    PhysicalRoot V z ↔ 0 < (residual a).eval z := by
  have e := (in_queue h m z).mp hz
  obtain ⟨u,_,p⟩ := sign_test h m e (law h m a₀ e fr)
  obtain ⟨hb,eq⟩ := ratio a c z (leading_ne h (h.orders m) e a₀.leading) u
  rw [p,Test.value,eq,residual,eval_mul,eval_neg,
    homogeneous_eval _ _ _ _ hb,homogeneous_eval _ _ _ _ hb]
  exact positivity_iff _ _ _ hb

end SU8.PaperTests
