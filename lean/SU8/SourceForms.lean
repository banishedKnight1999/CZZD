import SU8.ProgramInputs
import SU8.ResultantDegree

/-! Appendix C.2. Build the two interpolation tables and the
ancillary resultants from the same symbolic coefficient arrays. -/
open Polynomial SU8.IntegralResidual SU8.Elimination SU8.ReducedTransfer
open SU8.PolynomialProgram SU8.GridInterpolant
noncomputable section
namespace SU8.SourceForms
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {R S : Type} [CommRing R] [CommRing S]

structure Quartic (R : Type) [CommRing R] where
  u : R
  f : ℕ → R[X]
  g : ℕ → R[X]

structure Form (R : Type) [CommRing R] where
  t : IntegralResidual.Data R
  d : ℕ → R[X]
  left : Quartic R
  right : Quartic R
  u : R
  v : R
  w : R

def Quartic.change (a : Quartic R) (φ : R →+* S) : Quartic S :=
  ⟨φ a.u,Polynomial.map φ ∘ a.f,Polynomial.map φ ∘ a.g⟩

def Form.change (a : Form R) (φ : R →+* S) : Form S :=
  ⟨a.t.change φ,Polynomial.map φ ∘ a.d,a.left.change φ,a.right.change φ,φ a.u,φ a.v,φ a.w⟩

def det (d e : ℕ) (f g : ℕ → R[X]) := (syl d e f g).det

def aux (a : Quartic R) := C a.u * det 4 4 a.f a.g
def pi (a : Form R) := C a.u * det 3 72 a.t.b (marker a.t).coeff
def q (a : Form R) := C a.v * det 3 4 a.t.b a.t.q
def e (a : Form R) := C a.w * det 3 4 a.t.b a.d
def linear (a : Form R) := det 3 34 a.t.b a.t.p₁

def source (a : Form ℤ) : Source := ⟨pi a,aux a.left,aux a.right,q a,e a⟩

theorem det_map (φ : R →+* S) (d m : ℕ) (f g : ℕ → R[X]) :
    (det d m f g).map φ = det d m (Polynomial.map φ ∘ f) (Polynomial.map φ ∘ g) :=
  SU8.FixedProxy.map_syl (Polynomial.mapRingHom φ) _ _ _ _

theorem aux_map (φ : R →+* S) (r : Quartic R) : (aux r).map φ = aux (r.change φ) := by
  rw [aux,Polynomial.map_mul,Polynomial.map_C,det_map]
  rfl

theorem pi_map (φ : R →+* S) (r : Form R) : (pi r).map φ = pi (r.change φ) := by
  have h : Polynomial.map φ ∘ (marker r.t).coeff = (marker (r.t.change φ)).coeff := by
    rw [← change_marker]
    funext i
    rw [coeff_map];rfl
  rw [pi,Polynomial.map_mul,Polynomial.map_C,det_map,h]
  rfl

theorem q_map (φ : R →+* S) (r : Form R) : (q r).map φ = q (r.change φ) := by
  rw [q,Polynomial.map_mul,Polynomial.map_C,det_map];rfl

theorem e_map (φ : R →+* S) (r : Form R) : (e r).map φ = e (r.change φ) := by
  rw [e,Polynomial.map_mul,Polynomial.map_C,det_map];rfl

theorem node (φ : R →+* S) (f : R[X]) (i : ℕ) :
    φ (eval (i:R) f) = eval (i:S) (f.map φ) := by
  rw [← eval₂_at_apply,← eval_map,map_natCast]

variable {ι : Type} (b : Form (BitCost.Symbols ι))

def plan : Program ι where
  num i := eval (i:BitCost.Symbols ι) (pi b * (aux b.left*aux b.right))
  den i := eval (i:BitCost.Symbols ι) (q b ^ 8 * e b ^ 2)
  polars := b.t

theorem samples (x : ι → ℤ) : At (plan b) (source (b.change (MvPolynomial.eval x))) x := by
  constructor <;> funext i
  · change MvPolynomial.eval x (eval (i:BitCost.Symbols ι) _) = _
    rw [node,Polynomial.map_mul,Polynomial.map_mul,pi_map,aux_map,aux_map];rfl
  · change MvPolynomial.eval x (eval (i:BitCost.Symbols ι) _) = _
    rw [node,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,q_map,e_map];rfl

end SU8.SourceForms
