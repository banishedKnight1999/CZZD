import SU8.IntegerLocals
import SU8.ProxyStage

/-! A verifier can work on any bank providing the input and word.
The costs below refer only to signed integers and Gaussian integers. -/
open SU8.Circuit SU8.IntegerVerifier SU8.Encoding SU8.Word
open SU8.Proxy (G)
open Matrix
open scoped Kronecker
noncomputable section
namespace SU8.VerificationCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {S : Stage} {p : S.Shape → ℕ} {m n : ℕ} {α β : Type}
def Access (S : Stage) (p : S.Shape → ℕ)
    (t : ∀ i, S.In i → Block (p i) n) :=
  ∀ j, Z S (fun i x => (t i x j).val)

structure Ready (S : Stage) (u : Val S (Piece α)) : Prop where
  num : GM S (fun i x => (u i x).num)
  den : Z S (fun i x => (u i x).den)

variable {u v : Val S (Piece α)} {w : Val S (Piece β)}
  {a b : Val S G} {j k : Val S ℤ} {s : Val S Bool}

theorem Ready.constant (S : Stage) (r : Piece α) : Ready S (fun _ _ => r) :=
  ⟨GM.const _ _,Z.const _ _⟩

theorem Ready.mul [Fintype α] (h : Ready S u) (g : Ready S v) :
    Ready S (fun i x => (u i x).mul (v i x)) := ⟨h.num.mul g.num,h.den.mul g.den⟩

theorem Ready.kron (h : Ready S u) (g : Ready S w) :
    Ready S (fun i x => (u i x).kron (w i x)) :=
  ⟨fun l r => (h.num l.1 r.1).mul (g.num l.2 r.2),h.den.mul g.den⟩

theorem Ready.change (h : Ready S u) (g : SU8.Circuit.B S s) :
    Ready S (fun i x => (u i x).change (s i x)) := by
  refine ⟨?_,h.den⟩
  intro l r
  apply (Gaussian.ite g (h.num l r).neg (h.num l r)).congr
  intro i x
  simp only [Piece.change]
  split <;> rfl

theorem spin_cost (t : Z S j) (h : Gaussian S a) (g : Gaussian S b) :
    Ready S (fun i x => spinG (j i x) (a i x) (b i x)) := by
  refine ⟨?_,t⟩
  intro l r
  fin_cases l <;> fin_cases r
  · exact h
  · exact g
  · exact g.star.neg
  · exact h.star

theorem phase_cost [DecidableEq α] (t : Z S j) (h : Gaussian S a)
    (f : α → Prop) [DecidablePred f] :
    Ready S (fun i x => phasesG (j i x) (a i x) f) := by
  refine ⟨?_,t⟩
  apply GM.diagonal
  intro l
  by_cases e : f l
  · simpa only [if_pos e] using h
  simpa only [if_neg e] using h.star

end SU8.VerificationCost
