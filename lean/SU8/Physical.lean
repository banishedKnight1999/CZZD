import SU8.AxisTheorem
import SU8.Polar
/-! Existence of actual solutions to (3.5) for a target. The singular
case is included for the squared equation. No topology oracle occurs here. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation SU8.Polar
noncomputable section
namespace SU8.Physical

def Balanced (U : M8) (p : Axes) :=
  (H U p).trace = 0 ∧ ((H U p)^3).trace = 0

def Regular (U : M8) := ∀ p, Balanced U p → (K U p).det ≠ 0

def Pass (E : Triple) (T : M4) :=
  squared E T = 0 ∧ P₀ E T * P₁ E T ≤ 0 ∧ 0 < q T

theorem global (U : M8) (hu : Un U) (E : Triple) (c : Axes → ℝ) (hc : ∀ p, 0 < c p) :
    ∃ p : Axes, Balanced U p ∧ squared E ((c p:ℂ) • K U p) = 0 ∧
      ((K U p).det ≠ 0 → Pass E ((c p:ℂ) • K U p) ∧
        Rel (H U p) (K U p) (J U p) (polar ((c p:ℂ) • K U p)) ∧
        F E (polar ((c p:ℂ) • K U p)) = 0) := by
  obtain ⟨d,_,hh,hk,hj⟩ := make_data CSD.exists_csd hu
  letI : CompactSpace (witness U) := isCompact_iff_compactSpace.mp (witness_compact hu)
  have h := global_elimination Zero.zero_principle (cover hh hk hj) E c hc
  rw [hh,hk,hj] at h
  obtain ⟨p,ht,hb,hz,hr⟩ := h
  refine ⟨p,⟨ht,hb⟩,hz,?_⟩
  intro hdet
  obtain ⟨hs,hq,hR,hF⟩ := hr hdet
  exact ⟨⟨hz,hs,hq⟩,hR,hF⟩

theorem success {U : M8} (hu : Un U) (reg : Regular U) (E : Triple) :
    ∃ p, Balanced U p ∧ Pass E (K U p) := by
  obtain ⟨p,hp,_,h⟩ := global U hu E (fun _ => 1) (fun _ => one_pos)
  exact ⟨p,hp,by simpa using (h (reg p hp)).1⟩

/-- Every accepted scaled block recovers an exact matrix equality. -/
theorem reconstruct {U : M8} (hu : Un U) (E : Triple) {p : Axes}
    (hp : Balanced U p) {c : ℝ} (hc : 0 < c) (ht : Pass E ((c:ℂ) • K U p)) :
    ∃ (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = (outFrame p.2.val)ᴴ * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame p.1)ᴴ ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧
      B * Aᴴ = polar ((c:ℂ) • K U p) ∧ F E (B * Aᴴ) = 0 := by
  obtain ⟨u,A,B,P,Q,ha,hb,hP,hQ,hf,h⟩ := recover E (rotated_unit hu p)
    ((obs_rotated U p).trans (blocks U p)) hp.1 hp.2 hc ht.2.2 ht.1 ht.2.1
  exact ⟨u,A,B,P,Q,ha,hb,hP,hQ,
    cancel_frames _ _ _ _ (output_unit p.2) (input_ok p.1).1 hf,h⟩

end SU8.Physical
