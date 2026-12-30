import SU8.FunctionRoots
import SU8.RealTests
import SU8.RationalRound

/-! Exact division as a real operation with dyadic access. A
nonzero denominator is separated from zero at linear precision. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

open SU8.RootIsolation

def spare (k h : ℕ) := (3*h+5)+(k+1)

theorem guard_ok (k h : ℕ) : 2*((2:ℝ)^h+1)*tick (spare k h) ≤ 1 := by
  unfold tick
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_one]
  have b : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  apply le_trans _ (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (show h+2 ≤ spare k h by unfold spare;omega))
  rw [pow_add];linarith

theorem inv_accurate {x : ℝ} {a : ℤ} {h k : ℕ} {l : List ℤ}
    (p : presents h l x) (e : x ≠ 0) (r : Near x a (spare k h)) :
    Near x⁻¹ (invDigit a (spare k h) k) k := by
  have b := division_guard (a':=1) (b':=(a:ℝ)/2^(spare k h))
    (one_presents h) p e (by simpa only [sub_self,abs_zero] using (tick_pos (spare k h)).le)
    (by rw [abs_sub_comm];exact r) (guard_ok k h)
  have q := inv_round a (spare k h) k b.1
  have w := b.2
  have y : (2:ℝ)^(3*h+5)*tick (spare k h) = tick (k+1) := by
    unfold tick spare
    rw [pow_add _ (3*h+5)];field_simp
  rw [y,one_div,abs_sub_comm] at w
  apply (abs_sub_le _ (1/((a:ℝ)/2^(spare k h))) _).trans
  apply (add_le_add q w).trans
  unfold tick
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem A.inv (h : A S r) : A S (fun i x => (r i x)⁻¹) := by
  refine ⟨h.algebraic.inv,fun k v => ?_⟩
  obtain ⟨C,w⟩ := h.algebraic.height
  have j : Linear S (fun i => spare (k i) (C*S.bits i)) :=
    ((((Linear.bits S).mul C).mul 3).add (Linear.const S 5)).add v.succ
  obtain ⟨m,g,b⟩ := h.dyadic _ j
  have d := (((j.add v).integer).mul g).nearest (g.mul g)
  refine ⟨_,Z.ite (h.eq (A.zero S)) (Z.const S 0) d,fun i x => ?_⟩
  obtain ⟨_,a⟩ := w i x
  by_cases e : r i x = 0
  · simp [Near,e,(tick_pos _).le]
  · rw [if_neg (by simp [e])]
    exact inv_accurate a e (b i x)

theorem A.div (h : A S r) (g : A S s) : A S (fun i x => r i x/s i x) :=
  (h.mul g.inv).congr fun _ _ => (div_eq_mul_inv _ _).symm

theorem A.rat (S : Stage) (q : ℚ) : A S (fun _ _ => (q:ℝ)) :=
  ((A.int S q.num).div (A.int S q.den)).congr fun _ _ => by simp [Rat.cast_def]

end SU8.Circuit
