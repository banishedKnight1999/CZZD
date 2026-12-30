import SU8.FormulaStage
import SU8.GaussianStage
import SU8.PolynomialIsolation

/-! Cost of candidate generation, integer residual tests, duplicate
removal and computation of a requested refinement digit. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

theorem Linear.grid (d : Linear S k) (e : Linear S m) (n : ℕ) :
    Linear S (fun i => RootIsolation.bits n (k i) (m i)) :=
  ((d.add (((d.height n).add (Linear.const S 4)).right n)).add
    (e.right n)).add (Linear.const S 3)

theorem Poly.boxes (h : Poly S p) (d : Linear S l) (e : Linear S k) (n : ℕ) :
    Rows S (Gaussian S) (fun i x => RootIsolation.boxes n (l i) (k i) (p i x)) := by
  let r : Val S (List ℤ) := fun i x =>
    Newton.grid (height n (l i)) (k i) (RootIsolation.column n (p i x) true)
  exact (h.grid d e n false).flatMap (Q:=Gaussian S) (fun i x a => (r i x).map (fun b => (⟨a,b⟩:G)))
    (fun a u => (h.grid d e n true).map (Q:=Gaussian S) (fun i x b => (⟨a i x,b⟩:G)) fun _ v => ⟨u,v⟩)

theorem Poly.accepted (h : Poly S p) (d : Linear S l) (e : Linear S k) (n : ℕ) :
    Rows S (Gaussian S) (fun i x => RootIsolation.accepted n (l i) (k i) (p i x)) :=
  (h.boxes d (d.grid e n) n).filter (fun i x =>
    RootIsolation.keep (p i x) (bits n (l i) (k i)) (k i)) fun _ g => h.keep g (d.grid e n) e

theorem Linear.complex (e : Linear S k) : Gaussian S (fun i _ => (2:G)^(k i)) :=
  e.integer.gaussian.congr fun _ _ => by push_cast;rfl

theorem Gaussian.check (h : Gaussian S u) (g : Gaussian S v)
    (b : Linear S m) (c : Linear S k) (d : Linear S l) :
    B S (fun i x => RootIsolation.check (m i) (k i) (l i) (u i x) (v i x)) :=
  ((((d.complex.mul h).sub (c.complex.mul g)).norm).mul (b.integer.pow 2)).le
    (((Z.const S 2).mul (c.add d).integer).pow 2)

theorem Poly.initial (h : Poly S p) (d : Linear S l) (n : ℕ) :
    Rows S (Gaussian S) (fun i x => RootIsolation.initial n (l i) (p i x)) := by
  let t := fun i => SpectrumHeight.precision n (l i)
  have e := d.precision n
  exact (h.accepted d e n).prune (fun i _ => same n (l i) (t i) (t i))
    (fun _ _ a b => a.check b e (d.grid e n) (d.grid e n))

theorem Poly.improve (h : Poly S p) (d : Linear S l) (g : Gaussian S u)
    (e : Linear S m) (n : ℕ) :
    Gaussian S (fun i x => RootIsolation.improve n (l i) (p i x) (u i x) (m i)) := by
  have c := d.precision n
  exact (h.accepted d e n).find (Gaussian.closed S) (Gaussian.const S default)
    (fun i x => same n (l i) (SpectrumHeight.precision n (l i)) (m i) (u i x))
    fun _ b => g.check b c (d.grid c n) (d.grid e n)

theorem Z.digit (h : Z S z) (e : Linear S k) (d : Linear S l) :
    Z S (fun i x => RootIsolation.digit (z i x) (k i) (l i)) :=
  ((((Z.const S 2).mul h).mul d.integer).add e.integer).div ((Z.const S 2).mul e.integer)

theorem Poly.digits (h : Poly S p) (d : Linear S l) (g : Gaussian S u) (e : Linear S k) (n : ℕ) :
    Z S (fun i x => RootIsolation.digits n (l i) (p i x) (u i x) (k i)) := by
  have c := (d.precision n).add e.succ
  exact (h.improve d g c n).re.digit (d.grid c n) e

end SU8.Circuit
