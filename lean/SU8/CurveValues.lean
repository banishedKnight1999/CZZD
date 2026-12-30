import SU8.ComplexTables
import SU8.SignalValues
import SU8.SeriesMarker

/-! Substitute the lifted slope and input line in the same six
columns used to construct the exact integer projections. -/
open Polynomial SU8.ProxySymbols SU8.ProxyProgram SU8.ExactTables SU8.AnchorEquations
open SU8.BranchSeries SU8.BranchFiber SU8.GaussianPoly SU8.CoreEquations
open SU8.Weight SU8.PolarPolynomial SU8.SpinChart
noncomputable section
namespace SU8.ComplexTables
set_option maxHeartbeats 950000
set_option maxRecDepth 11500
set_option exponentiation.threshold 1100

def readout {T : Type} (r : Exceptional.Data) (φ : BranchFiber.B → T) : Terms T :=
  ⟨φ r.b,φ r.q,φ r.d,φ r.p₀,φ r.p₁⟩

variable (v : ExactTables.Vector) {T : Type} [CommRing T]
variable (ψ : ℂ →+* T) (u a : T)

theorem at_points (p : Two A) :
    eval a ((lift₂ v p).map (eval₂RingHom ψ u)) = points (ψ.comp (hom v)) u a p := by
  have e : (eval₂RingHom ψ u).comp (Polynomial.mapRingHom (hom v)) =
      eval₂RingHom (ψ.comp (hom v)) u := by
    apply RingHom.ext
    intro g
    change eval₂ ψ u (g.map (hom v)) = eval₂ _ _ _
    rw [eval₂_map]
  rw [lift₂,map_map,e,polynomial_point]

attribute [local irreducible] vars

def coords (i : T) := signals i (sample (ψ.comp (hom v)) i vars)
  (sample (ψ.comp (hom v)) (-i) vars)

variable [IsDomain T] [CharZero T]

theorem read_at (i : T) (hi : i^2 = -1) :
    let φ := fun p : BranchFiber.B => eval a (p.map (eval₂RingHom ψ u))
    let O := coords v ψ i
    readout (system v) φ = SpinChart.system u a i O ∧
    φ (system v).norm = normSq (direction (tx O) (tz O) u a) := by
  dsimp only
  simp only [readout,system,at_points]
  exact ⟨read_values _ _ hi _ _ _,read_length _ _ hi _ _ _⟩

theorem on_curve (z : ℂ) (w x : S) :
    let O := coords v c (c Complex.I)
    readout (system v) (fun p => curve p z w x) = SpinChart.system (c z+w) x (c Complex.I) O ∧
    curve (system v).norm z w x = normSq (direction (tx O) (tz O) (c z+w) x) :=
  read_at v c (c z+w) x (c Complex.I) (by rw [← map_pow,Complex.I_sq,map_neg,map_one])

theorem at_value (z x : ℂ) :
    let O := coords v (RingHom.id ℂ) Complex.I
    readout (system v) (fun p => value p z x) = SpinChart.system z x Complex.I O ∧
    value (system v).norm z x = normSq (direction (tx O) (tz O) z x) :=
  read_at v (RingHom.id ℂ) z x Complex.I Complex.I_sq

end SU8.ComplexTables
