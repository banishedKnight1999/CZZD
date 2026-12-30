import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dyadic probes and the sign update in Algorithm 1. -/

namespace SU8.SignTest

noncomputable section

def numerator (j : ℕ) (s : ℝ) : ℤ :=
  let i := ⌊s * 2^j⌋
  i + 504 - (i + 2^j + 504) % 1009

def cut (j : ℕ) (s : ℝ) : ℝ := (numerator j s : ℝ) / 2^j

/-- All probes reduce to the same point of the residue field. -/
theorem residue (j : ℕ) (s : ℝ) : (numerator j s + 2^j) % 1009 = 0 := by
  unfold numerator
  dsimp only
  omega

theorem cut_error (j : ℕ) (s : ℝ) : |cut j s - s| < 505 / 2^j := by
  let i : ℤ := ⌊s * 2^j⌋
  have h : i - 504 ≤ numerator j s ∧ numerator j s ≤ i + 504 := by
    unfold numerator i
    dsimp only
    omega
  have h₁ : (i : ℝ) - 504 ≤ numerator j s := by exact_mod_cast h.1
  have h₂ : (numerator j s : ℝ) ≤ (i : ℝ) + 504 := by exact_mod_cast h.2
  have below : (i : ℝ) ≤ s * 2^j := Int.floor_le _
  have above : s * 2^j < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have pos : (0 : ℝ) < 2^j := by positivity
  rw [cut, div_sub' pos.ne', abs_div, abs_of_pos pos,
      div_lt_div_iff_of_pos_right pos, abs_lt]
  constructor <;> linarith

/-- One or three simple real roots contribute to the endpoint product. -/
theorem reflected (v : List ℤ) (h : v.length = 1 ∨ v.length = 3) :
    (v.reverse.map Neg.neg).prod = -v.prod := by
  rw [List.map_reverse, List.prod_reverse]
  match v with
  | [] => simp at h
  | [a] => simp
  | [a, b] => simp at h
  | [a, b, c] => simp
  | _ :: _ :: _ :: _ :: t => simp at h

def keep (χ : ℝ → Bool) (l u x : ℝ) : ℝ × ℝ :=
  if χ x = χ l then (x, u) else (l, x)

/-- The choice of j gives 2^j times the current width at least 2^25. -/
theorem halve (χ : ℝ → Bool) (l u : ℝ) (j : ℕ)
    (cross : χ l ≠ χ u) (size : 2^25 ≤ (u - l) * 2^j) :
    let t := keep χ l u (cut j ((l + u) / 2))
    l ≤ t.1 ∧ t.1 < t.2 ∧ t.2 ≤ u ∧ χ t.1 ≠ χ t.2 ∧
      t.2 - t.1 ≤ 0.501 * (u - l) := by
  let x := cut j ((l + u) / 2)
  have small : (505 : ℝ) / 2^j < (u-l)/1000 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h : |x - (l + u) / 2| < (u - l) / 1000 :=
    (cut_error _ _).trans small
  obtain ⟨left, right⟩ := abs_lt.mp h
  change l ≤ (keep χ l u x).1 ∧ _
  by_cases he : χ x = χ l
  · simp only [keep, if_pos he, show cut j ((l + u) / 2) = x from rfl]
    exact ⟨by linarith, by linarith, le_rfl, he ▸ cross, by linarith⟩
  · simp only [keep, if_neg he, show cut j ((l + u) / 2) = x from rfl]
    exact ⟨le_rfl, by linarith, by linarith, Ne.symm he, by linarith⟩

end
end SU8.SignTest
