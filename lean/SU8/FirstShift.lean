import SU8.FifteenTests

/-! Each test excludes at most one index. The first index
that passes all fifteen tests exists among the sixteen specified shifts. -/
open SU8.Reconstruct SU8.SignTable SU8.CompilerRun SU8.Circuit SU8.CompiledCartan
open scoped ComplexConjugate
noncomputable section
namespace SU8.RegularShift
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {δ : ℝ} {i j : Fin 16}
def trial (δ : ℝ) (z : Triple) (i : Fin 16) := advanceTriple z (step δ i)
def Accepts (δ : ℝ) (z : Triple) := ∀ k : Check, δ/128 ≤ |(factor z k).val.im|

theorem test_quotient (δ : ℝ) (z : Triple) (i j : Fin 16) (k : Check) :
    (quotient (factor (trial δ z i) k) (factor (trial δ z j) k)).val =
      (ratio δ i j).val ^ rate k := by
  change (factor (trial δ z j) k).val * conj (factor (trial δ z i) k).val =
    ((step δ j).val * conj (step δ i).val) ^ rate k
  rw [trial,trial,advance_eq,advance_eq,map_mul,map_pow,mul_pow,mul_mul_mul_comm,
    mul_comm (factor z k).val,conj_unit,one_mul]

theorem no_two_failures (s : Scale δ) (z : Triple) (k : Check) (e : i < j)
    (a : |(factor (trial δ z i) k).val.im| < δ/128)
    (b : |(factor (trial δ z j) k).val.im| < δ/128) : False := by
  have t := failure_im a b
  rw [test_quotient] at t
  have g := (powers_im s e _ (rate_bounds k).2).2 (rate_bounds k).1
  linarith [s.1]

theorem trial_exists (s : Scale δ) (z : Triple) : ∃ i, Accepts δ (trial δ z i) := by
  by_contra! e
  have f (i : Fin 16) : ∃ k, |(factor (trial δ z i) k).val.im| < δ/128 := by
    simpa only [Accepts,not_forall,not_le] using e i
  choose bad g using f
  obtain ⟨i,j,v,b⟩ := Fintype.exists_ne_map_eq_of_card_lt bad (by simp [Check])
  have a := g i
  rw [b] at a
  rcases lt_or_gt_of_ne v with u|u
  · exact no_two_failures s z _ u a (g j)
  exact no_two_failures s z _ u (g j) a

theorem first_trial (s : Scale δ) (z : Triple) :
    ∃ i : Fin 16, Earliest id (fun j => Accepts δ (trial δ z j)) i :=
  earliest_exists id (Set.toFinite _) (trial_exists s z)

def choice (δ : ℝ) (s : Scale δ) (z : Triple) := (first_trial s z).choose
def shifted (δ : ℝ) (s : Scale δ) (z : Triple) := trial δ z (choice δ s z)

theorem chosen (s : Scale δ) (z : Triple) : Accepts δ (shifted δ s z) :=
  (first_trial s z).choose_spec.1

theorem choice_eq (s : Scale δ) (z : Triple) (i : Fin 16) :
    choice δ s z = i ↔ Accepts δ (trial δ z i) ∧ ∀ j, Accepts δ (trial δ z j) → i ≤ j := by
  constructor
  · rintro rfl;exact (first_trial s z).choose_spec
  intro b
  exact (first_trial s z).choose_spec.unique Function.injective_id b

end SU8.RegularShift
