import SU8.GridOutputs
import SU8.DecisionCost

/-! The three integer comparisons used for adaptive sign decisions.
Each optional reply stores a validity bit and a signed value. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

open SU8.IntegerProbe SU8.Refinement
variable {t t' : Val S (Option ℤ)} {f : Val S (ℕ → Option ℤ)}

structure Response (S : Stage) (t : Val S (Option ℤ)) : Prop where
  flag : B S (fun i x => (t i x).isSome)
  code : Z S (fun i x => (t i x).getD 0)

theorem Response.const (S : Stage) (x : Option ℤ) : Response S (fun _ _ => x) :=
  ⟨B.const S _,Z.const S _⟩

theorem Response.congr (h : Response S t) (e : ∀ i x, t i x = t' i x) : Response S t' :=
  (funext fun i => funext (e i) : t = t') ▸ h

theorem Response.ite (g : B S c) (h : Response S t) (e : Response S t') :
    Response S (fun i x => if c i x then t i x else t' i x) := by
  constructor
  · apply (B.ite g h.flag e.flag).congr;intro i x;dsimp only;split <;> rfl
  · apply (Z.ite g h.code e.code).congr;intro i x;dsimp only;split <;> rfl

theorem Response.positive (h : Response S t) : B S (fun i x => decide (t i x = some 1)) := by
  apply (h.flag.and (h.code.eq (Z.const S 1))).congr
  intro i x;cases t i x <;> simp

theorem Z.branches {y : Val S ℤ} (a : Z S z) (b : Z S w) (c : Z S y) :
    Response S (fun i x => branch (z i x) (w i x) (y i x)) := by
  have d := Z.const S 0
  apply (Response.ite (d.lt a) (Response.const S (some 1))
    (Response.ite (b.lt d) (Response.const S (some (-1)))
      (Response.ite (d.lt c) (Response.const S (some 0)) (Response.const S none)))).congr
  intro i x;simp only [branch,decide_eq_true_eq]

theorem Poly.scaleEval (h : Poly S p) (e : Z S z) (d : Z S w) (r : ℕ) :
    Z S (fun i x => IntegerProbe.scaleEval (p i x) r (z i x) (w i x)) :=
  Z.sum (Finset.range r) (fun j i x => (p i x).coeff j*(z i x)^j*(w i x)^(r-j))
    (fun j _ => ((h.coeff j).mul (e.pow j)).mul (d.pow _))

theorem Linear.growth (a : Linear S l) (b : Linear S m) (r : ℕ) :
    Linear S (fun i => ResidualWidth.growth (l i) (m i) r) :=
  ((Linear.const S r).add a).add ((b.add (Linear.const S 3)).right r)

theorem Poly.test (h : Poly S p) (a : Linear S l) (b : Linear S m)
    (d : Linear S k) (e : Z S z) (r : ℕ) :
    Response S (fun i x => IntegerProbe.test (p i x) r (l i) (m i) (k i) (z i x)) := by
  have g := (a.growth b r).integer
  have u := (h.scaleEval e d.integer r).mul d.integer
  have j := g.mul (d.integer.pow r)
  exact (u.sub j).branches (u.add j) (d.integer.sub
    (((Z.const S 2).mul g).mul (b.integer.add (Z.const S 1))))

end SU8.Circuit
