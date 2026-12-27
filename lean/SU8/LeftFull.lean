import SU8.LeftJoint
import SU8.SectorFull

open Matrix SU8.Word SU8.Marker SU8.Selection
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane SU8.Sectors
noncomputable section
namespace SU8.LeftFull

/-- The complete left triple. The shared phase is independent of the
meridian, which may be supplied by the right side after the phase is fixed. -/
theorem complete {X Y : M4} (h₀ : pairGate X ∈ SU P) (h₁ : pairGate Y ∈ SU P)
    (hf : F AxisTheorem.generators (Y * Xᴴ) = 0) :
    ∃ v : Circle, ∀ η : Circle, ∃ ξ r t a : Circle,
      TripleLeft (pairGate X * zz2 v * (twist ξ η r t a)ᴴ)
        (pairGate Y * zz2 v * (twist ξ η r t a)ᴴ) :=
  from_sectors simple_left h₀ h₁ hf

end SU8.LeftFull
