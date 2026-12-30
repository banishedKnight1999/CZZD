import SU8.DivisorNetwork
import SU8.PolynomialStage
import SU8.PrimitivePart

/-! Evaluate the content on a fixed list of coefficients. The cost includes the gcd,
division and sign decision for the polynomial supplied to the isolator. -/
open SU8.BitNetwork SU8.Interpolant Polynomial
noncomputable section
namespace SU8.Circuit
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

variable {S : Stage} {a b : Val S ℕ} {z w : Val S ℤ} {q : Val S ℤ[X]} {n : ℕ}

theorem N.gcd (h : N S a) (g : N S b) : N S (fun i x => Nat.gcd (a i x) (b i x)) := by
  apply h.binary g Nat.gcd .gcd (fun _ _ => rfl) CommonDivisor.gcdSheet_quasi
    (fun hn => CommonDivisor.gcd_run hn)
  intro x y n _ hx hy
  exact (CommonDivisor.gcd_size hx hy).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem Z.gcd (h : Z S z) (g : Z S w) : Z S (fun i x => GCDMonoid.gcd (z i x) (w i x)) := by
  apply (h.natAbs.gcd g.natAbs).cast.congr
  intro i x
  exact Int.coe_gcd _ _

theorem Poly.gcds (h : Poly S q) (n : ℕ) :
    Z S (fun i x => (Finset.range n).gcd (q i x).coeff) := by
  induction n with
  | zero => simpa using Z.const S 0
  | succ n ih =>
    apply ((h.coeff n).gcd ih).congr
    intro i x
    rw [Finset.range_add_one,Finset.gcd_insert]

theorem Poly.content (h : Poly S q) (v : ∀ i x, (q i x).natDegree = n) :
    Z S (fun i x => (q i x).content) := by
  apply (h.gcds (n+1)).congr
  intro i x
  exact (content_eq_gcd_range_of_lt _ _ (by rw [v];omega)).symm

theorem Poly.oriented (h : Poly S q) (v : ∀ i x, (q i x).natDegree = n)
    (u : ∀ i x, q i x ≠ 0) : Poly S (fun i x => Interpolant.oriented (q i x)) := by
  refine ⟨⟨n,fun i x => ((oriented_degree _).trans (v i x)).le⟩,fun j => ?_⟩
  have f := (h.coeff j).div (h.content v)
  apply (Z.ite ((h.coeff n).lt (Z.const S 0)) f.neg f).congr
  intro i x
  rw [oriented_coeff (u i x),Polynomial.leadingCoeff,v]
  simp

end SU8.Circuit
