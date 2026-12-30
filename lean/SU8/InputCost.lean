import SU8.PaperInput
import SU8.BitCost

/-! Bit widths in the initial rational-to-dyadic conversion. The
tariff prices shifts, signed divrem, comparison, parity and increment. -/
open SU8.BitCost
namespace SU8.PaperInput
set_option maxHeartbeats 900000

def fits (L : ℕ) (a : ℚ) := |a.num| ≤ (2:ℤ)^L ∧ (a.den:ℤ) ≤ 2^L

def intermediate (p : ℕ) (a : ℚ) :=
  let y := 2^(p+44)*a.num
  let d : ℤ := a.den
  [y,d,y/d,y%d,2*(y%d),(y/d)%2,y/d+1,read p a]

theorem conversion {a : ℚ} {L : ℕ} (h : fits L a) (p : ℕ) :
    ∀ t ∈ intermediate p a, |t| ≤ (2:ℤ)^(L+p+46) := by
  let y := (2:ℤ)^(p+44)*a.num
  let d : ℤ := a.den
  let b : ℤ := 2^(L+p+44)
  have hp : 0 < d := by unfold d;exact_mod_cast a.den_pos
  have hy : |y| ≤ b := by
    rw [show y = 2^(p+44)*a.num from rfl,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^(p+44))]
    unfold b
    rw [show L+p+44=p+44+L by omega,pow_add _ (p+44) L]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  have hd : d ≤ b := h.2.trans (pow_le_pow_right₀ (by decide) (by omega))
  have r := Int.emod_nonneg y hp.ne'
  have s := Int.emod_lt_of_pos y hp
  have z := Int.ediv_add_emod y d
  have q₀ : -b ≤ y/d := by
    by_contra hu
    have u := lt_of_not_ge hu
    have a := (abs_le.mp hy).1
    have e := mul_le_mul_of_nonneg_left (show y/d ≤ -b-1 by omega) hp.le
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ d by omega) (show 0 ≤ b by omega)]
  have q₁ : y/d ≤ b := by
    by_contra hu
    have u := lt_of_not_ge hu
    have a := (abs_le.mp hy).2
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ d by omega) (show 0 ≤ y/d by omega)]
  have c : |read p a| ≤ 4*b := by
    change |divEven y d| ≤ _
    unfold divEven
    simp only
    split <;> rw [abs_le] <;> omega
  change ∀ t ∈ [y,d,y/d,y%d,2*(y%d),(y/d)%2,y/d+1,read p a], _
  rw [show L+p+46=L+p+44+2 by omega,pow_add]
  change ∀ t ∈ _, |t| ≤ b * 2^2
  intro t ht
  simp only [List.mem_cons] at ht
  have h₀ := abs_le.mp c
  have h₁ := abs_le.mp hy
  rw [abs_le]
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h₃
  all_goals first | exact (List.not_mem_nil h₃).elim | omega

def conversionCost (A e L p : ℕ) := 128 * (8 * fast A e (L+p+46))
def constant (A e : ℕ) := 128*8*(A*46*(Nat.log 2 46+2)^e)

theorem charge (A e L p : ℕ) : conversionCost A e L p ≤ fast (constant A e) e (L+p+1) := by
  have t := (fast_mono A e (show L+p+46 ≤ 46*(L+p+1) by omega)).trans
    (fast_scale A e (by decide) (Nat.succ_pos _))
  exact (Nat.mul_le_mul_left 128 (Nat.mul_le_mul_left 8 t)).trans (le_of_eq (by
    unfold fast constant;ring))

end SU8.PaperInput
