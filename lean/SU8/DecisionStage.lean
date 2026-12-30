import SU8.DiskStage
import SU8.AdaptiveStage

/-! The sign test and its refinement digits are computed from the
same coefficient registers throughout the doubling loop. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

open SU8.IsolationDisk SU8.SpectrumHeight
variable {n : ℕ} {a₁ a₂ : Val S Disk}

open SU8.IntegerProbe SU8.Refinement

theorem Gaussian.lift (h : Gaussian S u) (k : S.Shape → ℕ) (r : State S) :
    Gaussian (loop S k r) (fun j => u j.1) := ⟨h.re.lift k r,h.im.lift k r⟩

theorem decide_sign (h : Poly S p) (g : Poly S q) (d : Linear S l)
    (b : Gaussian S u) (n r C : ℕ) (e : ∀ i, 1 ≤ l i) :
    B S (fun i x => decide (IntegerProbe.decideRoot r C (l i) (q i x)
      (digits n (l i) (p i x) (u i x)) = some 1)) := by
  let t := fun i => RationalDecision.target r C*l i
  have j : Linear S t := d.mul _
  have w (i : S.Shape) : 1 ≤ t i :=
    Nat.mul_pos (by unfold RationalDecision.target;omega) (e i)
  let f : Val S (ℕ → Option ℤ) := fun i x => attempt r C (l i) (q i x)
    (digits n (l i) (p i x) (u i x))
  apply adaptive (f:=f) j.steps
  intro a
  have m := d.lift (fun i => steps (t i)) a
  have k := j.doubled w a
  have y := (h.lift (fun i => steps (t i)) a).digits m (b.lift (fun i => steps (t i)) a) k n
  apply ((g.lift (fun i => steps (t i)) a).test m (m.mul C) k y r).congr
  intro i x;unfold f;rw [attempt,run_eq]

theorem Produced.passes (a : Produced S p n l a₁) (h : Poly S p) (g : Poly S q)
    (d : Linear S l) (r C : ℕ) (e : ∀ i, 1 ≤ l i) (hk : ∀ i x, (q i x).natDegree < r) :
    B S (fun i x => RootScan.passes r C (l i) (q i x) (a₁ i x).centre) := by
  obtain ⟨u,b,c⟩ := a
  apply (decide_sign h g d b n r C e).congr
  intro i x;rw [c,decideRoot,attempt_eq (hk i x)];rfl

def pickDisk (p q : ℤ[X]) (n v r C : ℕ) :=
  ((byReal (isolate n v p)).find?
    (fun a => RootScan.passes r C v q a.centre)).getD (disk n v p default)

theorem Poly.selected (h : Poly S p) (g : Poly S q) (d : Linear S l)
    (n r C : ℕ) (e : ∀ i, 1 ≤ l i) (hk : ∀ i x, (q i x).natDegree < r) :
    Produced S p n l (fun i x => pickDisk (p i x) (q i x) n (l i) r C) :=
  (h.ordered d n).find (Produced.closed _ _ _ _)
    (u:=fun i x => disk n (l i) (p i x) default)
    ⟨_,Gaussian.const S default,fun _ _ => rfl⟩
    (fun i x a => RootScan.passes r C (l i) (q i x) a.centre)
    (fun _ a => a.passes h g d r C e hk)

theorem pickDisk_eq {p q : ℤ[X]} {n v r C : ℕ} {u : RootScan.Stream}
    (h : RootScan.select r C v q (IsolationDisk.centres (isolate n v p)) = some u) :
    (pickDisk p q n v r C).centre = u := by
  rw [RootScan.select,IsolationDisk.centres,List.find?_map] at h
  unfold pickDisk
  simp only [Function.comp_def] at h
  obtain ⟨a,b,g⟩ := Option.map_eq_some_iff.mp h
  rw [b];exact g

end SU8.Circuit
