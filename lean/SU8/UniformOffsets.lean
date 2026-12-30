import SU8.MarkerDegree
import SU8.SourceControl

/-! Check degree offsets once on the unspecialized formulas. -/
open Polynomial SU8.ResultantDegree SU8.IntegralResidual
noncomputable section
namespace SU8.SourceForms
variable {R : Type} [CommRing R]

structure Degrees (r : Form R) : Prop where
  b : weighted 3 3 1 r.t.b
  p₀ : weighted 36 33 1 r.t.p₀
  p₁ : weighted 34 31 1 r.t.p₁
  q : weighted 4 4 1 r.t.q
  d : weighted 4 4 1 r.d
  lf : weighted 4 2 0 r.left.f
  lg : weighted 4 1 0 r.left.g
  rf : weighted 4 2 0 r.right.f
  rg : weighted 4 1 0 r.right.g

theorem transport {d h w : ℕ} {f : ℕ → R[X]} (φ : R →+* ℤ) (a : weighted d h w f) :
    weighted d h w (Polynomial.map φ ∘ f) :=
  fun i hi => natDegree_map_le.trans (a i hi)

theorem specialize {r : Form R} (h : Degrees r) (φ : R →+* ℤ) : Offsets (r.change φ) :=
  ⟨transport φ h.b,squared_weight (r:=(r.change φ).t) (transport φ h.p₀)
    (transport φ h.p₁) (transport φ h.q),transport φ h.q,transport φ h.d,transport φ h.p₁,
    ⟨transport φ h.lf,transport φ h.lg⟩,⟨transport φ h.rf,transport φ h.rg⟩⟩

end SU8.SourceForms
