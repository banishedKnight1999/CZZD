import SU8.RowStage
import SU8.NewtonStage
import SU8.ScaleStage
import SU8.GridCover

/-! A fixed degree gives a fixed tree of derivative calls, cuts
and paired trials. Precision affects only the cost of each trial. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.Newton

theorem Poly.pair (h : Poly S p) (g : Z S z) (l : Z S w) (e : Linear S k) (m : ℕ) :
    Rows S (Z S) (fun i x => Newton.pair (p i x) (z i x) (w i x) (k i) m) :=
  .cons (h.piece g l e m) (.cons (h.flip.piece l.neg g.neg e m).neg .nil)

theorem Poly.variants (h : Poly S p) (g : Z S z) (l : Z S w) (e : Linear S k) (m : ℕ) :
    Rows S (Z S) (fun i x => Newton.variants (p i x) (z i x) (w i x) (k i) m) :=
  (h.pair g l e m).append (h.neg.pair g l e m)

theorem Poly.trials (h : Poly S p) {a : Val S (List ℤ)} (v : Rows S (Z S) a)
    (e : Linear S k) (m : ℕ) :
    Rows S (Z S) (fun i x => Newton.trials (p i x) (k i) m (a i x)) :=
  v.flatMap (fun i x u => (a i x).flatMap (fun y => Newton.variants (p i x) u y (k i+1) m))
    fun u hu => v.flatMap (fun i x y => Newton.variants (p i x) (u i x) y (k i+1) m)
      fun _ hy => h.variants hu hy e.succ m

theorem Rows.cuts {a : Val S (List ℤ)} (v : Rows S (Z S) a) (g : Z S z) :
    Rows S (Z S) (fun i x => Newton.cuts (a i x) (z i x)) :=
  .cons g.neg (.cons g (v.flatMap (fun _ _ u => [u,u-3,u+3])
    (fun _ h => .cons h (.cons (h.sub (Z.const S 3)) (.cons (h.add (Z.const S 3)) .nil)))))

theorem Poly.guesses (h : Poly S p) (e : Linear S k) (m : ℕ) :
    Rows S (Z S) (fun i x => Newton.guesses (k i) m (p i x)) := by
  induction m generalizing p k with
  | zero => exact .nil
  | succ m ih =>
    have r := (ih h.deriv e.succ).cuts e.integer
    exact r.append (h.trials r e (startup (m+1)))

theorem Rows.poly {l : Val S (List ℤ)} (h : Rows S (Z S) l) :
    Poly S (fun i x => Newton.poly (l i x)) := by
  obtain ⟨d,v⟩ := h.bound
  refine ⟨⟨d,fun i x => (poly_degree (l i x)).trans (v i x)⟩,fun j => ?_⟩
  clear v
  induction h generalizing j with
  | nil => simpa [Newton.poly] using Z.const S 0
  | cons a _ ih =>
    cases j with
    | zero => simpa [Newton.poly] using a
    | succ j => simpa only [Newton.poly,coeff_add,coeff_X_mul,coeff_C,Nat.succ_ne_zero,if_false,zero_add] using ih j
  | branch b _ _ f g =>
    apply (Z.ite b (f j) (g j)).congr
    intro i x;dsimp only;split <;> rfl

theorem Rows.grid {l : Val S (List ℤ)} (h : Rows S (Z S) l) {v : S.Shape → ℕ}
    (e : Linear S k) (w : Linear S v) (m : ℕ) (r : ∀ i x, (l i x).length = m) :
    Rows S (Z S) (fun i x => Newton.grid (v i) (k i) (l i x)) := by
  apply ((h.poly.scale e.integer).guesses ((w.add e).add (Linear.const S 2)) m).congr
  intro i x;rw [Newton.grid,r]

end SU8.Circuit
