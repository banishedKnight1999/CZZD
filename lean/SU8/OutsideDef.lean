import SU8.LeftEmit
import SU8.RightLayers
import SU8.AxisTheorem

/-! The phase and azimuth dependencies of the two exterior constructions.
Both target pairs are exact, even for repeated singular values. -/
open Matrix SU8.Fiber SU8.Marker SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.ExteriorPhase


def Left : Prop :=
  ∀ {X Y : M4}, pairGate X ∈ SU P → pairGate Y ∈ SU P →
    F AxisTheorem.generators (Y*Xᴴ)=0 →
    ∃ v : Circle, ∀ η : Circle, ∃ ξ r t a : Circle,
      Sectors.TripleLeft (pairGate X*zz2 v*(twist ξ η r t a)ᴴ)
        (pairGate Y*zz2 v*(twist ξ η r t a)ᴴ)

def Right : Prop :=
  ∀ {R S : D}, R ∈ SU P → S ∈ SU P → ∀ v : Circle, ∃ η : Circle, ∀ ξ : Circle,
    ∃ (s w b : Circle) (l m n : RightLayers.Layer) (X Y : M),
      n.y=oneC ∧ X ∈ SU B ∧ Y ∈ SU B ∧
      (twist ξ η s w b)ᴴ*(zz2 v)ᴴ*R = (X ⊗ₖ Y) * n.pos * m.pos * l.pos ∧
      (twist ξ η s w b)ᴴ*(zz2 v)ᴴ*S = (X ⊗ₖ Y) * n.neg * m.neg * l.neg

/-- No sequence or perturbation in the external interface. -/
def ExactOutside (E : Triple) : Prop :=
  ∀ (A B R S : M4), Un A → Un B → Un R → Un S →
    A.det*B.det*(R.det*S.det) = 1 → F E (B*Aᴴ) = 0 →
    ∀ (w : Circle) (v : Full), Nonempty (Boundaries (frame (rotY w)) (frame v)
      (pairGate A) (pairGate B) (pairGate R) (pairGate S))

end SU8.ExteriorPhase
