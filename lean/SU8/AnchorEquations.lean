import SU8.CoreEquations
import SU8.PackedFactors

/-! Evaluation at the fixed determinant-one proxy. The equations
remain valid after the two characters map into an arbitrary
commutative algebra over F₁₀₀₉. -/
open Polynomial SU8.ProxySymbols SU8.ProxyResidue SU8.GaussianPoly
open SU8.PackedCubic SU8.Weight SU8.CoreEquations SU8.SpinChart SU8.Residue
open SU8.PolarPolynomial SU8.PackedLane
noncomputable section
namespace SU8.AnchorEquations
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1100

def symbolic := values (raw vars)
def inputLength := lengthSq (raw vars)

variable {S : Type} [CommRing S] {d : K} (φ : K →+* S)

include φ in
theorem i_sq : (469:S)^2 = -1 := by
  have e : (469:K)^2 = -1 := by decide
  simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg φ e

theorem char_post {P : Type} [CommRing P] (ψ : P →+* K) (a : K)
    (h : a^2 = -1) {b : S} (e : b^2 = -1) (hb : φ a = b) :
    character (φ.comp ψ) b e = φ.comp (character ψ a h) := by
  subst b
  ext x
  simp [char_val]

theorem left_image (hd : d ≠ 0) (hi : (469:S)^2 = -1) :
    change (character (φ.comp (atResidue d)) 469 hi) (raw vars) = change φ plus := by
  have h : (469:K)^2 = -1 := by decide
  rw [char_post φ (atResidue d) 469 h hi (by rw [map_ofNat])]
  exact congrArg (change φ) (ProxySymbols.positive hd h)

theorem right_image (hd : d ≠ 0) (hi : (-469:S)^2 = -1) :
    change (character (φ.comp (atResidue d)) (-469) hi) (raw vars) = change φ minus := by
  have h : (-469:K)^2 = -1 := by decide
  rw [char_post φ (atResidue d) (-469) h hi (by rw [map_neg,map_ofNat])]
  exact congrArg (change φ) (ProxySymbols.negative hd h)

theorem combined (hd : d ≠ 0) (s t : S) :
    let u := symbolic.map (points (φ.comp (atResidue d)) s t)
    merge u u = merge (system s t 469 (change φ plus)) (system s t (-469) (change φ minus)) := by
  have h := real_at (raw vars) (φ.comp (atResidue d)) 469 (i_sq φ) s t
  rw [left_image φ hd,right_image φ hd] at h
  exact h

def len (O : Signals S) (s t : S) := normSq (direction (tx O) (tz O) s t)

theorem combined_length (hd : d ≠ 0) (s t : S) :
    2*points (φ.comp (atResidue d)) s t inputLength =
    len (change φ plus) s t + len (change φ minus) s t := by
  have h := length_at (raw vars) (φ.comp (atResidue d)) 469 (i_sq φ) s t
  dsimp only at h
  rw [left_image φ hd,right_image φ hd] at h
  exact h

def cut (d : K) : A[X] →+* D := save.comp (Polynomial.mapRingHom (atResidue d))

theorem post_cut (ψ : D →+* S) (d : K) :
    ψ.comp (cut d) = eval₂RingHom ((ψ.comp inject).comp (atResidue d)) (ψ variableZ) := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [cut,inject_eq]
  · simp [cut,save_var]

theorem base_cut (d : K) :
    cut d = eval₂RingHom (inject.comp (atResidue d)) variableZ :=
  post_cut (RingHom.id D) d

end SU8.AnchorEquations
