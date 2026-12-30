import SU8.PolynomialStage

/-! Determine the last nonzero coefficient before scaling. Padding
the input with zero leading coefficients preserves the algorithm. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

def last (p : ℤ[X]) : ℕ → ℕ
  | 0 => 0
  | j+1 => if p.coeff (j+1) = 0 then last p j else j+1

theorem last_ok (p : ℤ[X]) (j : ℕ) (h : p.natDegree ≤ j) : last p j = p.natDegree := by
  induction j with
  | zero => simp [last,show p.natDegree = 0 by omega]
  | succ j ih =>
    rw [last]
    split
    next e =>
      apply ih
      by_contra! bad
      have u : p.natDegree = j+1 := by omega
      have g : p ≠ 0 := by intro a;simp [a] at u
      exact leadingCoeff_ne_zero.mpr g (by rw [leadingCoeff,u];exact e)
    next e =>
      have := le_natDegree_of_ne_zero e
      omega

theorem Poly.last (h : Poly S p) (j : ℕ) : N S (fun i x => Circuit.last (p i x) j) := by
  induction j with
  | zero => exact N.const S 0
  | succ j ih =>
    apply (N.ite ((h.coeff (j+1)).eq (Z.const S 0)) ih (N.const S (j+1))).congr
    intro i x;simp [Circuit.last]

theorem Poly.natDegree (h : Poly S p) : N S (fun i x => (p i x).natDegree) := by
  obtain ⟨d,e⟩ := h.degree
  exact (h.last d).congr fun i x => last_ok _ _ (e i x)

def boundedPower (x : ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 1
  | d+1 => if j = d+1 then x^(d+1) else boundedPower x j d

theorem boundedPower_eq (x : ℤ) {j d : ℕ} (h : j ≤ d) : boundedPower x j d = x^j := by
  induction d with
  | zero => simp [boundedPower,show j = 0 by omega]
  | succ d ih =>
    rw [boundedPower]
    split
    · congr;omega
    · exact ih (by omega)

theorem Z.bounded_pow (h : Z S z) (g : N S a) (d : ℕ) (e : ∀ i x, a i x ≤ d) :
    Z S (fun i x => z i x^(a i x)) := by
  have v (j : ℕ) : Z S (fun i x => boundedPower (z i x) (a i x) j) := by
    induction j with
    | zero => exact Z.const S 1
    | succ j ih =>
      apply (Z.ite (g.eq (N.const S (j+1))) (h.pow (j+1)) ih).congr
      intro i x;simp [boundedPower]
  exact (v d).congr (fun i x => boundedPower_eq _ (e i x))

theorem Poly.scale (h : Poly S p) (g : Z S z) :
    Poly S (fun i x => (p i x).scaleRoots (z i x)) := by
  obtain ⟨d,e⟩ := h.degree
  refine ⟨⟨d,fun i x => by rw [natDegree_scaleRoots];exact e i x⟩,fun j => ?_⟩
  have w := g.bounded_pow (h.natDegree.sub (N.const S j)) d
    (fun i x => (Nat.sub_le _ _).trans (e i x))
  exact ((h.coeff j).mul w).congr fun _ _ => (coeff_scaleRoots _ _ _).symm

end SU8.Circuit
