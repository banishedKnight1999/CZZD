import SU8.RealSignals

/-! Transversality of the real transfer plane, certified on the
same fixed Gaussian residue class as the six columns. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart SU8.ProxySymbols SU8.GaussianPoly
open SU8.ExactTables SU8.ComplexTables SU8.Residue SU8.FixedProxy
open scoped ComplexConjugate
noncomputable section
namespace SU8.PlaneResidue
set_option maxHeartbeats 2500000
set_option maxRecDepth 45000
set_option exponentiation.threshold 1100

def delta {R : Type} [CommRing R] (O : Signals R) :=
  tx O 0 * tz O 2 - tx O 2 * tz O 0

theorem anchor : delta (signals (469:K) X₀ Y₀) = 278 := by
  decide +kernel

theorem delta_map {R T : Type} [CommRing R] [CommRing T] (O : Signals R) (φ : R →+* T) :
    φ (delta O) = delta (SpinChart.change φ O) := by
  rw [delta,delta,map_sub,map_mul,map_mul,← tx_map,← tz_map]
  rfl

theorem vanish {v : ExactTables.Vector} {a : G A}
    (h : character (hom v) Complex.I Complex.I_sq a = 0) :
    applyAt v a.a = 0 ∧ applyAt v a.b = 0 := by
  have e (z : A) : hom v z = (applyAt v z:ℂ) := by
    rw [hom,RingHom.comp_apply];exact map_intCast castZ _ |>.trans (by simp)
  rw [char_val,e,e,mul_comm] at h
  have he := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at he hi
  exact ⟨he,hi⟩

attribute [local irreducible] vars
set_option maxHeartbeats 850000

theorem trans {v : ExactTables.Vector} (h : Line v) : delta (baseSignals v) ≠ 0 := by
  intro h₀
  let a := delta (ProxySymbols.raw vars)
  have hh : character (hom v) Complex.I Complex.I_sq a = 0 := by
    unfold a
    rw [delta_map,ProxySymbols.read]
    exact h₀
  obtain ⟨ha,hb⟩ := vanish hh
  obtain ⟨d,hd,e⟩ := h.point
  have k : character (ProxyResidue.atResidue d) 469 (by decide) a = 0 := by
    rw [char_val,← e,RingHom.comp_apply,RingHom.comp_apply,ha,hb,map_zero,mul_zero,add_zero]
  unfold a at k
  rw [delta_map,ProxySymbols.positive hd,anchor] at k
  exact (by decide : (278:K) ≠ 0) k

end SU8.PlaneResidue
