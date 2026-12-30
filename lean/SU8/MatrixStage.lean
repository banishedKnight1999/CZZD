import SU8.IsolationStage
import SU8.Reply

/-! Fixed-size Gaussian matrix operations, including determinants
and all adjugate entries. Transposition and conjugation do not
require any numerical approximation. -/
open Matrix SU8.RootIsolation
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {α : Type} {u v : Val S G} {p : S.Shape → ℕ}

theorem Gaussian.ite (e : B S c) (h : Gaussian S u) (g : Gaussian S v) :
    Gaussian S (fun i x => if c i x then u i x else v i x) := Gaussian.closed S e h g

theorem Gaussian.neg (h : Gaussian S u) : Gaussian S (fun i x => -u i x) :=
  ⟨h.re.neg,h.im.neg⟩

theorem Gaussian.star (h : Gaussian S u) : Gaussian S (fun i x => star (u i x)) :=
  ⟨h.re,h.im.neg⟩

theorem Gaussian.eq (h : Gaussian S u) (g : Gaussian S v) :
    B S (fun i x => decide (u i x = v i x)) := by
  apply ((h.re.eq g.re).and (h.im.eq g.im)).congr
  intro i x
  apply Bool.eq_iff_iff.mpr;simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun e => Zsqrtd.ext e.1 e.2,fun e => by simp [e]⟩

theorem Gaussian.sum_over (s : Finset α) (f : α → Val S G) (h : ∀ j ∈ s, Gaussian S (f j)) :
    Gaussian S (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gaussian.const S 0
  | @insert a s e ih =>
    simp only [Finset.sum_insert e]
    exact (h a (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem Gaussian.prod (s : Finset α) (f : α → Val S G) (h : ∀ j ∈ s, Gaussian S (f j)) :
    Gaussian S (fun i x => ∏ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gaussian.const S 1
  | @insert a s e ih =>
    simp only [Finset.prod_insert e]
    exact (h a (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

def GM (S : Stage) {α : Type} (M : Val S (Matrix α α G)) :=
  ∀ j k, Gaussian S (fun i x => M i x j k)

variable {M L : Val S (Matrix α α G)}

theorem GM.const (S : Stage) (M : Matrix α α G) : GM S (fun _ _ => M) :=
  fun _ _ => Gaussian.const _ _

theorem GM.add (h : GM S M) (g : GM S L) : GM S (fun i x => M i x + L i x) :=
  fun j k => (h j k).add (g j k)

theorem GM.sub (h : GM S M) (g : GM S L) : GM S (fun i x => M i x - L i x) :=
  fun j k => (h j k).sub (g j k)

theorem GM.smul (h : GM S M) (g : Gaussian S u) : GM S (fun i x => u i x • M i x) :=
  fun j k => g.mul (h j k)

theorem GM.dagger (h : GM S M) : GM S (fun i x => (M i x)ᴴ) :=
  fun j k => (h k j).star

theorem GM.mul [Fintype α] (h : GM S M) (g : GM S L) : GM S (fun i x => M i x*L i x) :=
  fun j k => Gaussian.sum_over Finset.univ (fun a i x => M i x j a * L i x a k)
    (fun a _ => (h j a).mul (g a k))

variable [DecidableEq α]

theorem GM.diagonal {f : Val S (α → G)} (h : ∀ j, Gaussian S (fun i x => f i x j)) :
    GM S (fun i x => Matrix.diagonal (f i x)) := by
  intro j k
  by_cases e : j = k
  · subst k;simpa using h j
  · simpa [Matrix.diagonal_apply,e] using Gaussian.const S 0

variable [Fintype α]

theorem GM.det (h : GM S M) : Gaussian S (fun i x => (M i x).det) := by
  simp only [Matrix.det_apply']
  apply Gaussian.sum_over
  intro j _
  apply (Gaussian.const S _).mul
  apply Gaussian.prod
  exact fun _ _ => h _ _

theorem GM.adjugate (h : GM S M) : GM S (fun i x => Matrix.adjugate (M i x)) := by
  intro j k
  simp only [Matrix.adjugate_apply]
  apply GM.det
  intro l r
  by_cases e : l = k
  · subst l;simpa using Gaussian.const S ((Pi.single j (1:G) : α → G) r)
  · simpa [e] using h l r

end SU8.Circuit
