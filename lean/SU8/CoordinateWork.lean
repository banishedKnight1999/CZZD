import SU8.IntegerWork

/-! Compute numerators and denominators from integer blocks
with the public precision. Products here have variable binary width. -/
open SU8.Circuit SU8.IntegerVerifier SU8.Encoding SU8.Word
open SU8.Proxy (G)
open Matrix
open scoped Kronecker
noncomputable section
namespace SU8.VerificationCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Stage} {p : S.Shape → ℕ} {m n : ℕ} {α β : Type}
variable {t : ∀ i, S.In i → Block (p i) n}
variable {f : ∀ i, S.In i → Block (p i) 3}
variable {r : ∀ i, S.In i → Block (p i) 2}
variable {c : ∀ i, S.In i → Block (p i) 1}

theorem radius_cost (u : Linear S p) : Z S (fun i _ => radius (p i)) :=
  (u.add (Linear.const _ 8)).integer.sub (Z.const _ 1)

theorem Access.squares (a : Access S p t) : Z S (fun i x => sumSq (t i x)) :=
  Z.sum Finset.univ (fun j i x => (t i x j).val^2) fun j _ => (a j).pow 2

theorem Access.factor (a : Access S p t) (u : Linear S p) :
    Z S (fun i x => SU8.IntegerVerifier.factor (t i x)) :=
  ((radius_cost u).pow 2).add a.squares

theorem Access.coord (a : Access S p t) (u : Linear S p) (j : Fin (n+1)) :
    Z S (fun i x => SU8.IntegerVerifier.coord (t i x) j) := by
  cases j using Fin.cases with
  | zero => exact ((radius_cost u).pow 2).sub a.squares
  | succ j => exact ((Z.const _ 2).mul (radius_cost u)).mul (a j)

theorem Access.real (a : Access S p t) (u : Linear S p) (j : Fin (n+1)) :
    Gaussian S (fun i x => realPart (t i x) j) := ⟨a.coord u j,Z.const _ 0⟩

theorem Access.complex (a : Access S p t) (u : Linear S p) (j l : Fin (n+1)) :
    Gaussian S (fun i x => complexPart (t i x) j l) := ⟨a.coord u j,a.coord u l⟩

theorem full_cost (a : Access S p f) (u : Linear S p) :
    Ready S (fun i x => fullG (f i x)) :=
  spin_cost (a.factor u) (a.complex u 0 3) (a.complex u 2 1)

theorem red_cost (a : Access S p r) (u : Linear S p) :
    Ready S (fun i x => redG (r i x)) :=
  spin_cost (a.factor u) (a.real u 0) (a.complex u 2 1)

theorem y_cost (a : Access S p c) (u : Linear S p) :
    Ready S (fun i x => yG (c i x)) :=
  spin_cost (a.factor u) (a.real u 0) (a.real u 1)

theorem z_cost (a : Access S p c) (u : Linear S p) :
    Ready S (fun i x => zG (c i x)) :=
  phase_cost (a.factor u) (a.complex u 0 1) (fun l : SU8.Word.B => l = 0)

theorem edge_cost (a : Access S p c) (u : Linear S p) (e : T ≃ T) :
    Ready S (fun i x => pairG e (c i x)) :=
  phase_cost (a.factor u) (a.complex u 0 1) (fun l => (e l).1=(e l).2.1)

end SU8.VerificationCost
