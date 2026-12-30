import SU8.NaturalStage

/-! An integer is encoded by its positive and negative parts.
All signed operations compute the canonical pair. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

theorem Z.congr (h : Z S z) (e : ∀ i x, z i x = w i x) : Z S w :=
  (funext fun i => funext (e i) : z = w) ▸ h

theorem Z.const (S : Stage) (k : ℤ) : Z S (fun _ _ => k) :=
  ⟨N.const S _,N.const S _⟩

theorem N.cast (h : N S a) : Z S (fun i x => (a i x : ℤ)) :=
  ⟨h.congr (by simp),(N.const S 0).congr (by simp)⟩

theorem Z.difference (h : N S a) (g : N S b) : Z S (fun i x => (a i x:ℤ)-b i x) :=
  ⟨(h.sub g).congr fun _ _ => (Int.toNat_sub _ _).symm,
    (g.sub h).congr fun _ _ => by rw [neg_sub,Int.toNat_sub]⟩

theorem Z.neg (h : Z S z) : Z S (fun i x => -z i x) :=
  ⟨h.minus,h.plus.congr (by simp)⟩

theorem Z.natAbs (h : Z S z) : N S (fun i x => (z i x).natAbs) :=
  (h.plus.add h.minus).congr fun _ _ => by omega

theorem Z.add (h : Z S z) (g : Z S w) : Z S (fun i x => z i x+w i x) :=
  (difference (h.plus.add g.plus) (h.minus.add g.minus)).congr fun _ _ => by omega

theorem Z.sub (h : Z S z) (g : Z S w) : Z S (fun i x => z i x-w i x) :=
  (h.add g.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem expand_product (x y : ℤ) :
    ((x.toNat*y.toNat + (-x).toNat*(-y).toNat:ℕ):ℤ) -
      ((x.toNat*(-y).toNat + (-x).toNat*y.toNat:ℕ):ℤ) = x*y := by
  have u : (x.toNat:ℤ)-(-x).toNat = x := by omega
  have v : (y.toNat:ℤ)-(-y).toNat = y := by omega
  push_cast
  conv => rhs;rw [← u,← v]
  ring

theorem Z.mul (h : Z S z) (g : Z S w) : Z S (fun i x => z i x*w i x) :=
  (difference ((h.plus.mul g.plus).add (h.minus.mul g.minus))
    ((h.plus.mul g.minus).add (h.minus.mul g.plus))).congr fun _ _ => expand_product _ _

theorem Z.pow (h : Z S z) (k : ℕ) : Z S (fun i x => z i x^k) := by
  induction k with
  | zero => simpa using Z.const S 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

end SU8.Circuit
