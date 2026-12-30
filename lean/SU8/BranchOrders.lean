import SU8.PaperCertificate
import SU8.Proxy

/-! Appendix C.2. From orders on the exceptional branches to the two
polynomial divisions. The simple roots of Q E are checked separately
by reduction. The simultaneous-singularity case uses one zero from
each of the two quartics. -/
open Polynomial
noncomputable section
namespace SU8.BranchOrders

variable {F : Type} [Field F]

theorem multiplicity_pow {q : F[X]} (hq : q ≠ 0) (a : F) (m : ℕ) :
    rootMultiplicity a (q^m) = m * rootMultiplicity a q := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq),ih,Nat.succ_mul]

theorem power_divides [IsAlgClosed F] {q p : F[X]} (hq : q ≠ 0) (sep : q.Separable)
    (m : ℕ) (orders : ∀ z : F, q.eval z = 0 → m ≤ rootMultiplicity z p) :
    q^m ∣ p := by
  by_cases h : p = 0
  · rw [h];exact dvd_zero _
  classical
  rw [Splits.dvd_iff_roots_le_roots (IsAlgClosed.splits _) (pow_ne_zero _ hq) h,
      Multiset.le_iff_count]
  intro z
  rw [count_roots,count_roots,multiplicity_pow hq]
  by_cases hz : IsRoot q z
  · have ht := rootMultiplicity_le_one_of_separable sep z
    exact (Nat.mul_le_mul_left m ht).trans ((mul_one m).le.trans (orders z hz))
  · rw [rootMultiplicity_eq_zero hz,mul_zero]; exact Nat.zero_le _

structure Local (p a b q e : F[X]) : Prop where
  atE : ∀ z, eval z e = 0 → 2 ≤ rootMultiplicity z p
  atQ : ∀ z, eval z q = 0 →
      8 ≤ rootMultiplicity z p ∨
        (6 ≤ rootMultiplicity z p ∧ eval z a = 0 ∧ eval z b = 0)

theorem divide [IsAlgClosed F] {p a b q e : F[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (he : e ≠ 0) (hp : p ≠ 0) (sep : (q*e).Separable)
    (h : Local p a b q e) : q^6 * e^2 ∣ p ∧ q^8 * e^2 ∣ p*(a*b) := by
  have le := power_divides he sep.of_mul_right 2 h.atE
  have lq : q^6 ∣ p := by
    apply power_divides hq sep.of_mul_left
    intro z hz
    rcases h.atQ z hz with hh|hh
    · exact le_trans (by decide : 6 ≤ 8) hh
    · exact hh.1
  have lq' : q^8 ∣ p*(a*b) := by
    apply power_divides hq sep.of_mul_left
    intro z hz
    rw [rootMultiplicity_mul (mul_ne_zero hp (mul_ne_zero ha hb)),
        rootMultiplicity_mul (mul_ne_zero ha hb)]
    rcases h.atQ z hz with hh|⟨hh,za,zb⟩
    · omega
    · have ra := (rootMultiplicity_pos ha).mpr (show IsRoot a z from za)
      have rb := (rootMultiplicity_pos hb).mpr (show IsRoot b z from zb)
      omega
  exact ⟨sep.isCoprime.pow.mul_dvd lq le,
    sep.isCoprime.pow.mul_dvd lq' (dvd_mul_of_dvd_left le _)⟩

def extC (p : ℚ[X]) := p.map (algebraMap ℚ ℂ)

theorem rational_division {p a b q e : ℚ[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : q ≠ 0) (he : e ≠ 0) (hp : p ≠ 0) (sep : (q*e).Separable)
    (h : Local (extC p) (extC a) (extC b) (extC q) (extC e)) :
    q^6 * e^2 ∣ p ∧ q^8 * e^2 ∣ p*(a*b) := by
  let i := algebraMap ℚ ℂ
  have s : (q.map i * e.map i).Separable := by rw [← Polynomial.map_mul];exact sep.map
  have d := divide (Polynomial.map_ne_zero (f:=i) ha) (Polynomial.map_ne_zero (f:=i) hb)
    (Polynomial.map_ne_zero (f:=i) hq) (Polynomial.map_ne_zero (f:=i) he)
    (Polynomial.map_ne_zero (f:=i) hp) s h
  rw [← map_dvd_map' i,← map_dvd_map' i (x:=q^8*e^2)]
  simpa only [Polynomial.map_mul,Polynomial.map_pow] using d

end SU8.BranchOrders
