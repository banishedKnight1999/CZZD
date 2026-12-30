import SU8.GridInterpolant
import SU8.IntegralResidual

/-! Compile fixed symbolic coefficient formulas. The formulas, their
degrees and the scale in the height bound are uniform in the input. -/
open Polynomial SU8.BitCost SU8.RootFamily SU8.GridInterpolant SU8.ReducedTransfer
open SU8.Algorithm SU8.IntegralTransfer
noncomputable section
namespace SU8.PolynomialProgram
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {ι : Type}
abbrev Ring (ι : Type) := Symbols ι

def expr (p : (Ring ι)[X]) (i : ℕ) := (symbolic_formula (p.coeff i)).choose
def code (p : (Ring ι)[X]) := (List.range (p.natDegree+1)).map (expr p)
def scale (p : (Ring ι)[X]) := weight (code p)

theorem spec (p : (Ring ι)[X]) (x : ι → ℤ) (i : ℕ) :
    run x (expr p i) = (p.map (MvPolynomial.eval x)).coeff i := by
  rw [coeff_map]
  exact (symbolic_formula (p.coeff i)).choose_spec x

theorem height_bound (p : (Ring ι)[X]) {x : ι → ℤ} {v : ℕ}
    (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v) :
    small (p.map (MvPolynomial.eval x)) (scale p*v) := by
  intro i
  by_cases hi : i < p.natDegree+1
  · rw [← spec]
    have hm : expr p i ∈ code p := List.mem_map_of_mem (List.mem_range.mpr hi)
    exact (book_bound hv hx (tariff:=id) monotone_id (code p)).2.1 _ (List.mem_map_of_mem hm)
  · have h : (p.map (MvPolynomial.eval x)).natDegree ≤ p.natDegree := natDegree_map_le
    rw [coeff_eq_zero_of_natDegree_lt (by omega),abs_zero]
    positivity

def price (A e v : ℕ) (p : (Ring ι)[X]) := ((code p).map (bill (fast A e) v)).sum
def budget (A e : ℕ) (p : (Ring ι)[X]) :=
  scale p*(A*(scale p+2)*(Nat.log 2 (scale p+2)+2)^e)

theorem charge (p : (Ring ι)[X]) (A e : ℕ) {v : ℕ} (hv : 1 ≤ v) :
    price A e v p ≤ fast (budget A e p) e v := by
  have b := (book_bound (x:=fun _ : ι => 0) hv (fun _ => by simp)
    (fast_mono A e) (code p)).2.2
  have w : scale p*v+2 ≤ (scale p+2)*v := by rw [Nat.add_mul];omega
  exact b.trans ((Nat.mul_le_mul_left _ ((fast_mono A e w).trans
    (fast_scale A e (by omega) hv))).trans (le_of_eq (by unfold budget fast scale; ring)))

structure Program (ι : Type) where
  num : ℕ → Ring ι
  den : ℕ → Ring ι
  polars : IntegralResidual.Data (Ring ι)

variable (b : Program ι)
def P := polynomial (Finset.range 295) b.num b.den
def F := IntegralResidual.signPoly b.polars
def k := (F b).natDegree+1
def H := scale (P b) + scale (F b) + 1

def At (s : Source) (x : ι → ℤ) :=
  MvPolynomial.eval x ∘ b.num = N s ∧ MvPolynomial.eval x ∘ b.den = D s

def data (x : ι → ℤ) := IntegralResidual.real (b.polars.change (MvPolynomial.eval x))

theorem paired {s : Source} {x : ι → ℤ} (hs : At b s x) :
    (P b).map (MvPolynomial.eval x) = equation s ∧
    ∀ y, value ((F b).map (MvPolynomial.eval x)) y = (PaperTests.residual (data b x)).eval y := by
  constructor
  · rw [P,map_polynomial,hs.1,hs.2];rfl
  · rw [F,IntegralResidual.change_sign]
    exact IntegralResidual.sign_eq _

theorem bounds {x : ι → ℤ} {v : ℕ} (hv : 1 ≤ v) (hx : ∀ i, |x i| ≤ 2^v) :
    small ((P b).map (MvPolynomial.eval x)) (H b*v) ∧
    small ((F b).map (MvPolynomial.eval x)) (H b*v) := by
  constructor
  · exact fun i => (height_bound (P b) hv hx i).trans
      (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right v (by unfold H;omega)))
  · exact fun i => (height_bound (F b) hv hx i).trans
      (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right v (by unfold H;omega)))

end SU8.PolynomialProgram
