import SU8.ScaleStage
import SU8.ListTests
import SU8.GaussianResidual

/-! Integer real and imaginary parts suffice for complex residuals. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

structure Gaussian (S : Stage) (u : Val S G) : Prop where
  re : Z S (fun i x => (u i x).re)
  im : Z S (fun i x => (u i x).im)

theorem Gaussian.congr (h : Gaussian S u) (e : ∀ i x, u i x = v i x) : Gaussian S v :=
  (funext fun i => funext (e i) : u = v) ▸ h

theorem Gaussian.const (S : Stage) (r : G) : Gaussian S (fun _ _ => r) :=
  ⟨Z.const _ _,Z.const _ _⟩

theorem Z.gaussian (h : Z S z) : Gaussian S (fun i x => (z i x:G)) :=
  ⟨h.congr fun _ _ => (Zsqrtd.intCast_re _).symm,
    (Z.const S 0).congr fun _ _ => (Zsqrtd.intCast_im _).symm⟩

theorem Gaussian.add (h : Gaussian S u) (g : Gaussian S v) :
    Gaussian S (fun i x => u i x+v i x) := ⟨h.re.add g.re,h.im.add g.im⟩

theorem Gaussian.sub (h : Gaussian S u) (g : Gaussian S v) :
    Gaussian S (fun i x => u i x-v i x) := by
  constructor
  · apply (h.re.sub g.re).congr;intro i x;simp [sub_eq_add_neg]
  · apply (h.im.sub g.im).congr;intro i x;simp [sub_eq_add_neg]

theorem Gaussian.mul (h : Gaussian S u) (g : Gaussian S v) :
    Gaussian S (fun i x => u i x*v i x) :=
  ⟨(h.re.mul g.re).add (((Z.const S (-1)).mul h.im).mul g.im),
    (h.re.mul g.im).add (h.im.mul g.re)⟩

theorem Gaussian.pow (h : Gaussian S u) (n : ℕ) : Gaussian S (fun i x => u i x^n) := by
  induction n with
  | zero => simpa using Gaussian.const S 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Gaussian.norm (h : Gaussian S u) : Z S (fun i x => (u i x).norm) :=
  (h.re.mul h.re).sub (((Z.const S (-1)).mul h.im).mul h.im)

theorem Gaussian.closed (S : Stage) : Closed S (Gaussian S) := by
  intro c a b e h g
  constructor
  · apply (Z.ite e h.re g.re).congr;intro i x;dsimp only;split <;> rfl
  · apply (Z.ite e h.im g.im).congr;intro i x;dsimp only;split <;> rfl

theorem Gaussian.sum (n : ℕ) (f : ℕ → Val S G) (h : ∀ j, Gaussian S (f j)) :
    Gaussian S (fun i x => ∑ j ∈ Finset.range n, f j i x) := by
  induction n with
  | zero => simpa using Gaussian.const S 0
  | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (h n)

theorem Poly.gaussian (h : Poly S p) (g : Gaussian S u) :
    Gaussian S (fun i x => eval₂ (Int.castRingHom G) (u i x) (p i x)) := by
  obtain ⟨d,e⟩ := h.degree
  apply (Gaussian.sum (d+1) (fun j i x => ((p i x).coeff j:G)*(u i x)^j)
    (fun j => (h.coeff j).gaussian.mul (g.pow j))).congr
  intro i x
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (e i x))]
  rfl

theorem Poly.keep (h : Poly S p) (g : Gaussian S u) (b : Linear S k) (d : Linear S m) :
    B S (fun i x => RootIsolation.keep (p i x) (k i) (m i) (u i x)) := by
  obtain ⟨n,e⟩ := h.degree
  have t := ((h.scale b.integer).gaussian g).norm
  have l := d.integer.bounded_pow h.natDegree n e
  have r := b.integer.bounded_pow h.natDegree n e
  exact (t.mul (l.pow 2)).lt (r.pow 2)

end SU8.Circuit
