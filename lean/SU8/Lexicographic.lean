import SU8.PhaseCoordinates

/-! Test lexicographic order on finite real and complex
tuples before rounding. Phase order compares real parts first. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open SU8.Reconstruct
variable {D α β γ κ : Type} {F : Domain D}
variable [Coordinates α] [LinearOrder β] {f : α → β}

def Key (f : α → β) :=
  ∀ ⦃J : Type⦄ ⦃G : Domain J⦄ ⦃a b : J → α⦄, Ok G a → Ok G b →
    Test G (fun d => f (a d) < f (b d))

theorem Key.le (h : Key f) {a b : D → α} (p : Ok F a) (q : Ok F b) :
    Test F (fun d => f (a d) ≤ f (b d)) := (h q p).not.congr fun _ => not_lt

theorem Key.eq (h : Key f) {a b : D → α} (p : Ok F a) (q : Ok F b) :
    Test F (fun d => f (a d) = f (b d)) :=
  ((h.le p q).and (h.le q p)).congr fun _ => le_antisymm_iff.symm

theorem Key.real : Key (id : ℝ → ℝ) := by
  intro J G a b u v
  exact u.real.lt v.real

def complexKey (z : ℂ) := toLex (z.re,z.im)
def phaseKey (z : Circle) := complexKey z.val

theorem Key.complex : Key complexKey := by
  intro J G a b u v
  exact ((u.re.lt v.re).or ((u.re.eq v.re).and (u.im.lt v.im))).congr fun _ =>
    by rw [Prod.Lex.lt_iff]; rfl

theorem Key.phase : Key phaseKey := by
  intro J G a b u v
  exact Key.complex u.val v.val

theorem complexKey_injective : Function.Injective complexKey := by
  intro x y h
  exact Complex.ext (congrArg (fun a => (ofLex a).1) h) (congrArg (fun a => (ofLex a).2) h)

theorem phaseKey_injective : Function.Injective phaseKey :=
  complexKey_injective.comp Subtype.val_injective

def tupleKey (ι : Type) (f : α → β) (x : ι → α) : Lex (ι → β) := toLex fun i => f (x i)

omit [Coordinates α] [LinearOrder β] in
theorem tupleKey_injective (ι : Type) (h : Function.Injective f) :
    Function.Injective (tupleKey ι f) := by
  intro x y e
  exact funext fun j => h (congrArg (fun a : Lex (ι → β) => ofLex a j) e)

theorem Key.tuple (ι : Type) [LinearOrder ι] [Finite ι] [WellFoundedLT ι] (h : Key f) :
    Key (tupleKey ι f) := by
  intro J G x y a b
  exact Test.any (w:=fun i d => (∀ j, j < i → f (x d j) = f (y d j)) ∧ f (x d i) < f (y d i))
    fun i => (Test.univ (w:=fun j d => j < i → f (x d j) = f (y d j)) fun j =>
      (Test.const G _).imp (h.eq (a.entry j) (b.entry j))).and (h (a.entry i) (b.entry i))

variable [Coordinates γ] [LinearOrder κ] {g : γ → κ}

def bothKeys (f : α → β) (g : γ → κ) (x : α × γ) := toLex (f x.1,g x.2)

theorem Key.both (a : Key f) (b : Key g) : Key (bothKeys f g) := by
  intro J G x y m n
  exact ((a m.fst n.fst).or ((a.eq m.fst n.fst).and (b m.snd n.snd))).congr fun _ =>
    by rw [Prod.Lex.lt_iff]; rfl

end SU8.SignTable
