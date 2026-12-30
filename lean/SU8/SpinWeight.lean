import SU8.SpinChart
import SU8.PolarWeight

/-! The degree of the transverse direction in z is offset by c.
No relation on the entries of the proxy is used for these bounds. -/
open Matrix SU8.Weight SU8.PolarPolynomial
noncomputable section
namespace SU8.SpinChart
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

variable {R S : Type} [CommRing R] [CommRing S]
variable (φ : R →+* S) (f : Rule S)
variable (h : ∀ x : R, f.has 0 (φ x))

def controlled (f : Rule S) (x : Vec S) := ∀ j, f.has (1,0) (x j)

include h

theorem tangent_weight {z : S} (hz : f.has (0,1) z) (X Z : Vec R) :
    ∀ j, f.has (0,1) (tangent (φ ∘ X) (φ ∘ Z) z j) := by
  have low (k : Fin 3) : f.has (0,1) (2*φ (X k) - z*φ (Z k)) := by
    have hc := h (2*X k)
    rw [map_mul,map_ofNat] at hc
    exact f.sub (f.mono (by decide : (0:B) ≤ (0,1)) hc) (f.mul hz (h _))
  intro j
  fin_cases j
  · exact low 2
  · exact f.zero _
  · exact f.neg (low 0)

theorem direction_weight {z c : S} (hz : f.has (0,1) z) (hc : f.has (1,-1) c) (X Z : Vec R) :
    controlled f (direction (φ ∘ X) (φ ∘ Z) z c) := by
  have e : pole (φ ∘ X) (φ ∘ Z) = φ ∘ pole X Z := by
    funext j
    fin_cases j <;> simp [pole]
  intro j
  rw [direction,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact f.add (f.mono (by decide : (0:B) ≤ (1,0)) (h (pole X Z j)))
    (f.mul hc (tangent_weight φ f h hz X Z j))

theorem combination_weight (O : Signals R) {x : Vec S} (hx : controlled f x) :
    Low f (combine (change φ O) x) := by
  have a (U : Family R) : f.mat (1,0) (∑ j, x j • φ.mapMatrix (U j)) := by
    intro i k
    rw [Matrix.sum_apply]
    exact f.sum _ _ (fun j _ => f.mul (hx j) (h (U j i k)))
  exact ⟨a (fun j => (O j).a),a (fun j => (O j).b),
    a (fun j => (O j).c),a (fun j => (O j).d)⟩

theorem chart_weight {z c : S} (hz : f.has (0,1) z) (hc : f.has (1,-1) c) (O : Signals R) :
    Low f (combine (change φ O) (direction (tx (change φ O)) (tz (change φ O)) z c)) := by
  rw [← tx_map,← tz_map]
  exact combination_weight φ f h O (direction_weight φ f h hz hc _ _)

theorem generators_weight (i : R) : Constant f (generators (φ i)) := by
  rw [← generators_map]
  exact fun j a b => h (generators i j a b)

theorem system_weight {z c : S} (hz : f.has (0,1) z) (hc : f.has (1,-1) c)
    (i : R) (O : Signals R) :
    Bounds f (system z c (φ i) (change φ O)) := by
  rw [system,← map_neg]
  exact terms_bound f (square_bound f hz) (generators_weight φ f h _)
    (generators_weight φ f h _) (split_bound f (chart_weight φ f h hz hc O) hz)

theorem norm_weight {z c : S} (hz : f.has (0,1) z) (hc : f.has (1,-1) c) (X Z : Vec R) :
    f.has (2,0) (normSq (direction (φ ∘ X) (φ ∘ Z) z c)) :=
  f.sum _ _ fun j _ => f.pow 2 (direction_weight φ f h hz hc X Z j)

end SU8.SpinChart
