import SU8.PolynomialStage
import SU8.IndexStage

/-! Each Newton update evaluates the integer polynomial and its
derivative and uses a signed Euclidean quotient. The clamping
bound also covers trials whose endpoints are out of order. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

theorem Poly.below (h : Poly S p) (g : Z S z) (l : Z S w) (v : N S a) :
    B S (fun i x => Newton.below (p i x) (z i x) (w i x) (a i x)) := by
  have u := g.add v.cast
  apply ((u.le l).and ((h.eval u).lt (Z.const S 0))).congr
  intro i x
  apply Bool.eq_iff_iff.mpr;simp [Newton.below]

theorem Poly.start (h : Poly S p) (g : Z S z) (l : Z S w) (e : Linear S k) (m : ℕ) :
    Z S (fun i x => Newton.start (p i x) (z i x) (w i x) (k i) m) := by
  have u := test_locate (f:=fun i x => Newton.below (p i x) (z i x) (w i x)) e m
    (fun v r _ d => (h.lift v r).below (g.lift v r) (l.lift v r) d)
  exact l.min (g.add u.cast)

theorem Poly.step (h : Poly S p) (g : Z S z) (l : Z S w) :
    Z S (fun i x => Newton.step (p i x) (z i x) (w i x)) :=
  g.max (l.min (l.sub ((h.eval l).div (h.deriv.eval l))))

theorem clamp (p : ℤ[X]) (a x : ℤ) (j : ℕ) :
    (Newton.iterate p a x j).natAbs ≤ a.natAbs+x.natAbs := by
  induction j with
  | zero => simp [Newton.iterate]
  | succ j ih =>
    rw [Newton.iterate,Newton.step]
    have l := min_le_left (Newton.iterate p a x j)
      (Newton.iterate p a x j - eval (Newton.iterate p a x j) p /
        eval (Newton.iterate p a x j) (derivative p))
    omega

def signed (z : Val S ℤ) : Banks S := fun i =>
  register (fun x => (z i x).toNat) ∪ register (fun x => (-(z i x)).toNat)

theorem Z.build (h : Z S z) : Can S (signed (S:=S) z) := h.plus.build.both h.minus.build

theorem Z.of_build (d : N S a) (e : ∀ i x, (z i x).natAbs ≤ a i x)
    (u : Can S (signed (S:=S) z))
    (pos : FitsLinear S (fun i x => (z i x).toNat) → Uniform S (fun i x => (z i x).toNat))
    (neg : FitsLinear S (fun i x => (-(z i x)).toNat) → Uniform S (fun i x => (-(z i x)).toNat)) :
    Z S z :=
  ⟨d.smaller (fun i x => by have := e i x;omega)
      (u.provides fun _ => (join.mp (Feeds.refl _)).1) pos,
    d.smaller (fun i x => by have := e i x;omega)
      (u.provides fun _ => (join.mp (Feeds.refl _)).2) neg⟩

theorem Poly.iterate (h : Poly S p) (g : Z S z) (l : Z S w) (e : Short S k) :
    Z S (fun i x => Newton.iterate (p i x) (z i x) (w i x) (k i)) := by
  let y (i : S.Shape) (j : ℕ) (x : S.In i) := Newton.iterate (p i x) (z i x) (w i x) j
  let r : State S := ⟨fun i j => register (fun x => (y i j x).toNat) ∪
    register (fun x => (-(y i j x)).toNat),
    fun i j x => ((y i j x).toNat, (-(y i j x)).toNat)⟩
  have m := g.natAbs.add l.natAbs
  have t : Z (loop S k r) (fun i => y i.1 i.2) :=
    Z.of_build (m.lift k r) (fun _ _ => clamp _ _ _ _) (current S k r)
      (fun s => Uniform.reader Program.Frame.first s (fun _ _ => rfl))
      (fun s => Uniform.reader Program.Frame.second s (fun _ _ => rfl))
  have a := (h.lift k r).step (g.lift k r) t
  have d := execute_loop (r:=r) e
    ⟨l.build,l.plus.program,l.minus.program⟩ ⟨a.build,a.plus.program,a.minus.program⟩
  exact Z.of_build m (fun i x => clamp _ _ _ _) d.1 (fun _ => d.2.1) (fun _ => d.2.2)

theorem Poly.piece (h : Poly S p) (g : Z S z) (l : Z S w) (e : Linear S k) (m : ℕ) :
    Z S (fun i x => Newton.refinePiece (p i x) (z i x) (w i x) (k i) m) :=
  h.iterate g (h.start g l e m) e.rounds

end SU8.Circuit
