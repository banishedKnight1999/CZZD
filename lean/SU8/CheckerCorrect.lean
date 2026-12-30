import SU8.SameExecution
import SU8.AcceptWord

/-! An accepted certificate bounds the error for every consistent
target. The compiler produces an accepted certificate. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.IntegerVerifier SU8.WireFormat

variable {p : ℕ} {R : Input} {a b : List Bool}

theorem strict_dyadic (p n : ℕ) :
    (((n:ℚ) / 2^(p+44):ℚ):ℝ) < 0.263 * eta p ↔ 1000*n < 263*2^44 := by
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, eta, pow_add,
    mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity),
    mul_comm (2^p:ℝ) (2^44:ℝ), ← mul_assoc,
    mul_lt_mul_iff_of_pos_right (by positivity)]
  rw [show (0.263:ℝ) = 263/1000 by norm_num, div_mul_eq_mul_div,
    lt_div_iff₀ (by norm_num), mul_comm (n:ℝ)]
  norm_cast

theorem checker_sound (hp : 1 ≤ p) (h : accept p R a b = true) :
    ∃ w : Code p, a = write w ∧ b.length = 44 ∧
      let W := matrix8 (Rounding.nativePoint w)
      let v := readCertificate p b
      W ∈ SU (Fin 8) ∧ v = check R w ∧ (v:ℝ) < 0.263 * eta p ∧
      ∀ U : Mat8, ‖asMatrix R-U‖ ≤ 1/2^(p+37) → ‖W-U‖ ≤ (v:ℝ) := by
  obtain ⟨w,t,e,d,k⟩ := (accept_iff hp _ _ _).mp h
  refine ⟨w,t,e,?_⟩
  dsimp only
  rw [Rounding.native_output,readCertificate,d]
  refine ⟨special_word _,computed_ratio _ _,(strict_dyadic _ _).mpr k,?_⟩
  intro U hu
  rw [computed_ratio,check_eq]
  exact (Encoding.verifier _ _ _ _ hu).1

theorem checker_complete (hp : 1 ≤ p) {U : Proxy.M 7} {s : Strs}
    (h : Tracks p s R U) : accept p R s.1 s.2 = true := by
  obtain ⟨d,rfl,rfl,_,rfl,v⟩ := h
  refine (accept_iff hp _ _ _).mpr ⟨result d,rfl,v.reportSize,?_,?_⟩
  · rw [computed_eq]
    exact unsigned_binary _ _ (report_small d)
  apply (strict_dyadic (digits d) _).mp
  rw [computed_ratio]
  exact v.strict

end SU8.EndToEnd
