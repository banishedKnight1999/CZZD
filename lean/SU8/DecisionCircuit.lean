import SU8.IntegerProbe

/-! The three comparisons come from fixed integer formulas. Their
input widths include the scaled centre and the powers of two. -/
open SU8.BitCost SU8.ResidualWidth SU8.RootFamily Polynomial Finset
noncomputable section
namespace SU8.IntegerProbe
set_option maxHeartbeats 1150000

def env (f : ℤ[X]) (k v h κ : ℕ) (n : ℤ) : ℕ → ℤ
  | 0 => n
  | 1 => 2^κ
  | 2 => 2^(growth v h k)
  | 3 => 2^h
  | i+4 => f.coeff i

abbrev varX (i : ℕ) : Symbols ℕ := MvPolynomial.X i
def poly (k : ℕ) : Symbols ℕ :=
  ∑ i ∈ range k, varX (i+4)*varX 0^i*varX 1^(k-i)

def compiled (p : Symbols ℕ) := (symbolic_formula p).choose

def left (k : ℕ) := compiled (poly k*varX 1-varX 2*varX 1^k)
def right (k : ℕ) := compiled (poly k*varX 1+varX 2*varX 1^k)
def middle := compiled (varX 1-2*varX 2*(varX 3+1))
def formulas (k : ℕ) := [left k,right k,middle]

def answer (k : ℕ) (x : ℕ → ℤ) :=
  branch (run x (left k)) (run x (right k)) (run x middle)

theorem eval_poly (f : ℤ[X]) (k v h κ : ℕ) (n : ℤ) :
    MvPolynomial.eval (env f k v h κ n) (poly k) = scaleEval f k n (2^κ) := by
  simp only [poly,varX,map_sum,map_mul,map_pow,MvPolynomial.eval_X,env,scaleEval]

theorem run_compiled (p : Symbols ℕ) (x : ℕ → ℤ) :
    run x (compiled p) = MvPolynomial.eval x p := (symbolic_formula p).choose_spec x

theorem run_eq (f : ℤ[X]) (k v h κ : ℕ) (n : ℤ) :
    answer k (env f k v h κ n) = test f k v h κ n := by
  simp only [answer,left,right,middle,run_compiled,map_sub,map_add,map_mul,map_pow,
    map_ofNat,map_one,eval_poly,varX,MvPolynomial.eval_X,env,test]

def width (k v h κ : ℕ) := κ+h+2+growth v h k+v

theorem setup {f : ℤ[X]} {k v h κ : ℕ} {z : ℝ} {n : ℤ} (hf : small f v)
    (hz : |z| ≤ 2^h+1) (a : |(n:ℝ)/2^κ-z| ≤ 1/2^κ) :
    ∀ i, |env f k v h κ n i| ≤ 2^(width k v h κ) := by
  have c : |n| ≤ (2:ℤ)^(κ+(h+2)) := by
    have u := (close hz a).1
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^κ),
      div_le_iff₀ (by positivity),mul_comm,← pow_add] at u
    exact_mod_cast u
  have grow {i : ℕ} (t : i ≤ width k v h κ) := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) t
  intro i
  match i with
  | 0 => exact c.trans (grow (by unfold width;omega))
  | 1 =>
    rw [env,abs_of_pos (by positivity : (0:ℤ) < 2^κ)]
    exact grow (by unfold width;omega)
  | 2 =>
    rw [env,abs_of_pos (by positivity : (0:ℤ) < 2^(growth v h k))]
    exact grow (by unfold width;omega)
  | 3 =>
    rw [env,abs_of_pos (by positivity : (0:ℤ) < 2^h)]
    exact grow (by unfold width;omega)
  | i+4 => exact (hf i).trans (grow (by unfold width;omega))

end SU8.IntegerProbe
