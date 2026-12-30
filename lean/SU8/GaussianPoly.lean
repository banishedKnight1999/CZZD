import SU8.Bivariate
import SU8.SpinWeight

/-! Integral coefficientwise complex arithmetic. The map to an
arbitrary algebra substitutes z and c only after taking real parts. -/
open Polynomial SU8.Radical SU8.Weight SU8.PolarPolynomial SU8.SpinChart
noncomputable section
namespace SU8.GaussianPoly
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

abbrev G (R : Type) [CommRing R] := Pair (-1:R)
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def imag (R : Type) [CommRing R] : G R := root (-1:R)
def inc (R : Type) [CommRing R] : R →+* G R := base (-1:R)
def promote (φ : R →+* S) : G R →+* G S :=
  Radical.change φ (by rw [map_neg,map_one])
def embed (R : Type) [CommRing R] : R →+* Two R := C.comp C
def inject (R : Type) [CommRing R] := promote (embed R)
def xx (R : Type) [CommRing R] : G (Two R) := inc _ (c R)
def zz (R : Type) [CommRing R] : G (Two R) := inc _ (z R)

def character (φ : R →+* S) (i : S) (hi : i^2 = -1) : G R →+* S :=
  lift φ i (by rw [map_neg,map_one];exact hi)

theorem char_val (φ : R →+* S) (i : S) (hi : i^2 = -1) (v : G R) :
    character φ i hi v = φ v.a+i*φ v.b := rfl

theorem char_inc (φ : R →+* S) (i : S) (hi : i^2 = -1) (v : R) :
    character φ i hi (inc R v) = φ v := by simp [character,inc]
theorem char_imag (φ : R →+* S) (i : S) (hi : i^2 = -1) :
    character φ i hi (imag R) = i := by simp [character,imag]

theorem char_comp (φ : R →+* S) (ψ : S →+* T) (i : T) (hi : i^2 = -1) :
    (character ψ i hi).comp (promote φ) = character (ψ.comp φ) i hi := rfl

def points (φ : R →+* S) (z c : S) : Two R →+* S :=
  eval₂RingHom (eval₂RingHom φ z) c

theorem points_comp (φ : R →+* S) (z c : S) :
    (points φ z c).comp (embed R) = φ := by
  ext x
  simp [points,embed]

theorem points_c (φ : R →+* S) (s t : S) : points φ s t (c R) = t := by
  simp [points,c]
theorem points_z (φ : R →+* S) (s t : S) : points φ s t (z R) = s := by
  simp [points,z]

def build (O : Signals (G R)) : Terms (G (Two R)) :=
  system (zz R) (xx R) (imag _) (SpinChart.change (inject R) O)

def realPart (a : Terms (G R)) : Terms R := ⟨a.b.a,a.q.a,a.d.a,a.p₀.a,a.p₁.a⟩

def rule (R : Type) [CommRing R] : Rule (G (Two R)) :=
  (axes R).extend (-1) 0 ((axes R).neg (by simpa using (axes R).one))

theorem injected (x : G R) : (rule R).has 0 (inject R x) := by
  refine ⟨scalar x.a,?_⟩
  change (axes R).has ((0:B)-0) (C (C x.b))
  rw [sub_zero];exact scalar _

theorem build_bound (O : Signals (G R)) : Bounds (rule R) (build O) := by
  have hz : (rule R).has (0,1) (zz R) := ⟨z_bound,(axes R).zero _⟩
  have hc : (rule R).has (1,-1) (xx R) := ⟨c_bound,(axes R).zero _⟩
  have hi : inject R (imag R) = imag (Two R) :=
    change_root (embed R) (by rw [map_neg,map_one])
  rw [build,← hi]
  exact system_weight (inject R) (rule R) injected hz hc _ _

theorem real_bound (O : Signals (G R)) :
    Bounds (axes R) (realPart (build O)) := by
  have h := build_bound O
  exact ⟨h.b.1,h.q.1,h.d.1,h.p₀.1,h.p₁.1⟩

theorem build_at (O : Signals (G R)) (φ : R →+* S) (i : S) (hi : i^2 = -1) (s t : S) :
    (build O).map (character (points φ s t) i hi) =
      system s t i (SpinChart.change (character φ i hi) O) := by
  have hm : (character (points φ s t) i hi).comp (inject R) = character φ i hi := by
    rw [inject,char_comp,points_comp]
  rw [build,system_map,zz,xx,char_inc,char_inc,points_z,points_c,char_imag]
  have comp (a : G R →+* G (Two R)) (b : G (Two R) →+* S) :
      SpinChart.change b (SpinChart.change a O) = SpinChart.change (b.comp a) O := rfl
  rw [comp,hm]

def merge (a b : Terms S) : Terms S :=
  ⟨a.b+b.b,a.q+b.q,a.d+b.d,a.p₀+b.p₀,a.p₁+b.p₁⟩

theorem real_sum (φ : R →+* S) (i : S) (hi : i^2 = -1) (a : Terms (G R)) :
    merge ((realPart a).map φ) ((realPart a).map φ) =
      merge (a.map (character φ i hi))
        (a.map (character φ (-i) (by rw [neg_sq,hi]))) := by
  simp only [merge,realPart,Terms.map,char_val]
  congr 1 <;> ring

theorem real_at (O : Signals (G R)) (φ : R →+* S) (i : S) (hi : i^2 = -1) (s t : S) :
    let u := (realPart (build O)).map (points φ s t)
    merge u u = merge
      (system s t i (SpinChart.change (character φ i hi) O))
      (system s t (-i) (SpinChart.change (character φ (-i) (by rw [neg_sq,hi])) O)) := by
  dsimp only
  rw [real_sum _ i hi,build_at,build_at]

end SU8.GaussianPoly
