import SU8.CodeVerifier

/-! Appendix C.1. Exact arithmetic on the input. Each coordinate is
read once as a numerator and positive denominator. The modular correction
is applied to the rounded grid, with no further read of the input. -/
open Matrix SU8.Proxy SU8.Encoding SU8.Budget
namespace SU8.PaperInput

def divEven (a b : ℤ) : ℤ :=
  let q := a / b
  let r := a % b
  if 2*r < b ∨ 2*r = b ∧ q%2 = 0 then q else q+1

theorem divEven_eq (a b : ℤ) (hb : 0 < b) :
    divEven a b = evenRound ((a:ℝ)/b) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have e : (b:ℝ) * ((a/b:ℤ):ℝ) + ((a%b:ℤ):ℝ) = (a:ℝ) := by
    exact_mod_cast Int.ediv_add_emod a b
  have l : (0:ℝ) ≤ ((a%b:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hb.ne'
  have r : ((a%b:ℤ):ℝ) < b := by exact_mod_cast Int.emod_lt_of_pos a hb
  have q : ⌊(a:ℝ)/b⌋ = a/b := by
    rw [Int.floor_eq_iff,le_div_iff₀ hp,div_lt_iff₀ hp]
    constructor <;> nlinarith
  have lo : (a:ℝ)/b < ((a/b:ℤ):ℝ)+1/2 ↔ 2*(a%b)<b := by
    rw [div_lt_iff₀ hp]
    have k : (2:ℝ)*((a%b:ℤ):ℝ) < b ↔ 2*(a%b)<b := by norm_cast
    rw [← k]
    constructor <;> intro h <;> nlinarith
  have eq : (a:ℝ)/b = ((a/b:ℤ):ℝ)+1/2 ↔ 2*(a%b)=b := by
    rw [div_eq_iff hp.ne']
    have k : (2:ℝ)*((a%b:ℤ):ℝ) = b ↔ 2*(a%b)=b := by norm_cast
    rw [← k]
    constructor <;> intro h <;> nlinarith
  simp only [divEven,evenRound,q,lo,eq,Int.even_iff]

def read (p : ℕ) (a : ℚ) : ℤ := divEven (2^(p+44)*a.num) a.den

theorem read_eq (p : ℕ) (a : ℚ) :
    read p a = evenRound (grid p * (a:ℝ)) := by
  rw [read,divEven_eq _ _ (by exact_mod_cast a.den_pos),Rat.cast_def,grid]
  push_cast
  rw [mul_div_assoc]

def residue (g y : ℤ) := y + ((g-y+504)%1009-504)

theorem centered (g y : ℤ) :
    -504 ≤ residue g y - y ∧ residue g y - y ≤ 504 ∧
    residue g y % 1009 = g % 1009 := by
  unfold residue;omega

theorem unique (g y a : ℤ) (h : -504 ≤ a-y) (k : a-y ≤ 504) (e : a%1009 = g%1009) :
    a = residue g y := by unfold residue;omega

theorem scaled_grid (p : ℕ) (x : ℝ) :
    2^(p+54)*(x/grid p) = 1024*x := by
  rw [show p+54=p+44+10 by omega,pow_add _ (p+44),grid]
  field_simp
  ring

theorem adjust_eq (p : ℕ) (r : F) (y : ℤ) :
    congrRound p r ((y:ℝ)/grid p) =
      residue ((2:F)^(p+54)*r).val (1024*y) := by
  let a : ℤ := ((2:F)^(p+54)*r).val
  have h := abs_le.mp (nearest_error ((((1024*y:ℤ):ℝ)-a)/1009))
  let k := nearest ((((1024*y:ℤ):ℝ)-a)/1009)
  have l : -504 ≤ a + 1009*k - 1024*y ∧ a + 1009*k - 1024*y ≤ 504 := by
    have g : (-505:ℤ) < a + 1009*k - 1024*y := by
      have s : (-505:ℝ) < (a:ℝ) + 1009*k - ((1024*y:ℤ):ℝ) := by unfold k;linarith
      exact_mod_cast s
    have f : a + 1009*k - 1024*y < (505:ℤ) := by
      have s : (a:ℝ) + 1009*k - ((1024*y:ℤ):ℝ) < 505 := by unfold k;linarith
      exact_mod_cast s
    omega
  have hh := unique a (1024*y) (a+1009*k) l.1 l.2 (by omega)
  unfold congrRound
  dsimp only
  rw [scaled_grid]
  simpa only [k,a,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using hh

end SU8.PaperInput
