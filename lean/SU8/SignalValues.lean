import SU8.SignalMirror
import SU8.CoreEquations

/-! Evaluation of the integral columns is valid over any domain
of characteristic zero containing a square root of minus one. -/
open SU8.PolarPolynomial SU8.SpinChart SU8.ProxySymbols SU8.GaussianPoly
noncomputable section
namespace SU8.CoreEquations
set_option maxRecDepth 7500
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1100

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain S] [CharZero S]
variable (φ : R →+* S) (i : S) (hi : i^2 = -1) (f : ProxyProgram.Index → R) (z a : S)

theorem merge_inj {a b : Terms S} (h : merge a a = merge b b) : a = b := by
  have e : ∀ x y : S, x+x = y+y → x = y := by
    intro x y h
    rw [← two_mul,← two_mul] at h
    exact mul_left_cancel₀ (by norm_num : (2:S) ≠ 0) h
  cases a
  cases b
  simp only [merge,Terms.mk.injEq] at h ⊢
  exact ⟨e _ _ h.1,e _ _ h.2.1,e _ _ h.2.2.1,e _ _ h.2.2.2.1,e _ _ h.2.2.2.2⟩

include hi in
theorem read_values :
    (values (raw f)).map (points φ z a) =
      system z a i (signals i (sample φ i f) (sample φ (-i) f)) := by
  apply merge_inj
  have h := real_at (raw f) φ i hi z a
  dsimp only at h
  rw [ProxySymbols.read,ProxySymbols.read,neg_neg,signals_flip,system_flip] at h
  exact h

include hi in
theorem read_length :
    points φ z a (lengthSq (raw f)) =
      let O := signals i (sample φ i f) (sample φ (-i) f)
      normSq (direction (tx O) (tz O) z a) := by
  apply mul_left_cancel₀ (by norm_num : (2:S) ≠ 0)
  have h := length_at (raw f) φ i hi z a
  dsimp only at h
  rw [ProxySymbols.read,ProxySymbols.read,neg_neg,signals_flip,tx_flip,tz_flip,← two_mul] at h
  exact h

end SU8.CoreEquations
