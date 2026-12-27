import Mathlib.Topology.Instances.Matrix
import SU8.Marker
import SU8.Compatibility
import SU8.Balance
/-! The link between the three preceding proofs. The axes are concrete
spheres, the moments are computed from ordered angles and the marker
is the matrix polynomial, not an arbitrary sign-valued oracle. -/
noncomputable section
namespace SU8.Selection
open Real Matrix SU8.Marker SU8.Compatibility
abbrev S2 := {v : Fin 3 → ℝ // ∑ i, v i ^ 2 = 1}
abbrev S1 := {z : ℂ // ‖z‖ = 1}
abbrev Axes := S2 × S1

def revX (p : Axes) : Axes :=
  (⟨-p.1.val, by simpa using p.1.property⟩,p.2)
def revY (p : Axes) : Axes :=
  (p.1,⟨-p.2.val, by simpa using p.2.property⟩)

theorem flipX : Function.Involutive revX := by
  intro x
  ext <;> simp [revX]
theorem flipY : Function.Involutive revY := by
  intro x
  ext <;> simp [revY]
theorem isoX : Isometry revX := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Prod.dist_eq,revX,Subtype.dist_eq]
theorem isoY : Isometry revY := by
  apply Isometry.of_dist_eq
  intro x y
  simp [Prod.dist_eq,revY,Subtype.dist_eq]

structure Angles where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  h0 : 0 ≤ a
  h1 : a ≤ b
  h2 : b ≤ c
  h3 : c ≤ d
  h4 : d ≤ π / 2

def moments (u : Angles) : ℂ :=
  ⟨cos (2*u.a) + cos (2*u.b) + cos (2*u.c) + cos (2*u.d),
   cos (2*u.a)^3 + cos (2*u.b)^3 + cos (2*u.c)^3 + cos (2*u.d)^3⟩
theorem balanced (u : Angles) : moments u = 0 ↔
    (u.a+u.d = π/2 ∧ u.b+u.c = π/2) := by
  rw [SU8.Balance.balanceIff u.h0 u.h1 u.h2 u.h3 u.h4, Complex.ext_iff]
  rfl

/-- Geometric input still to be supplied from a concrete rotated CSD.
    G includes the relative matrices in all allowed output frames. -/
structure CSDData (θ : Axes → Angles) (G : Set (Axes × M4)) : Prop where
  cm : Continuous fun p => moments (θ p)
  mx : ∀ p, moments (θ (revX p)) = -moments (θ p)
  my : ∀ p, moments (θ (revY p)) = -moments (θ p)
  compact : IsCompact G
  lift : ∀ p, moments (θ p) = 0 → ∃ R, (p,R) ∈ G
  connected : ∀ p, moments (θ p) = 0 → IsPreconnected {R | (p,R) ∈ G}
  inRev : ∀ p R, (p,R) ∈ G → ∃ z : ℂ, ‖z‖ = 1 ∧ (revX p,z • (-R)) ∈ G
  outRev : ∀ p R, (p,R) ∈ G → ∃ z : ℂ, ‖z‖ = 1 ∧ (revY p,z • (-Rᴴ)) ∈ G

theorem selection_from_csd_data (bu : ZeroPrinciple revX revY)
    (E : Triple) (θ : Axes → Angles) (G : Set (Axes × M4)) (d : CSDData θ G) :
    ∃ p R, (p,R) ∈ G ∧ (θ p).a+(θ p).d = π/2 ∧
      (θ p).b+(θ p).c = π/2 ∧ F E R = 0 := by
  have nz (p : Axes) : p.2.val ≠ 0 := by
    intro h
    have h1 := p.2.property
    simp [h] at h1
  have cf : Continuous (F E) := F_continuous E id (by
    intro i j
    exact (continuous_apply j).comp (continuous_apply i))
  have fx : ∀ p R, (p,R) ∈ G → ∃ V, (revX p,V) ∈ G ∧ F E V = F E R := by
    intro p R hp
    obtain ⟨z,hz,h⟩ := d.inRev p R hp
    exact ⟨_,h,(F_reversals E R z hz).1⟩
  have fy : ∀ p R, (p,R) ∈ G → ∃ V, (revY p,V) ∈ G ∧ F E V = -F E R := by
    intro p R hp
    obtain ⟨z,hz,h⟩ := d.outRev p R hp
    exact ⟨_,h,(F_reversals E R z hz).2⟩
  obtain ⟨p,R,hp,hr,hf⟩ := compatible_axes isoX isoY flipX flipY bu
    (fun p => moments (θ p)) (fun p => p.2.val) d.cm (continuous_subtype_val.comp continuous_snd)
    nz d.mx d.my (fun _ => rfl) (fun _ => rfl) G d.compact d.lift d.connected (F E) cf fx fy
  exact ⟨p,R,hr,((balanced _).mp hp).1,((balanced _).mp hp).2,hf⟩

end SU8.Selection
