import SU8.NewtonStart

/-! An integer-only refinement on a regular piece. The sign queries
and the number of Newton steps grow logarithmically in the width
in bits, including when the root is very close to one endpoint. -/
open Polynomial Set
noncomputable section
namespace SU8.Newton
set_option maxHeartbeats 1000000

def refinePiece (p : ℤ[X]) (a b : ℤ) (w k : ℕ) := solve w p a (start p a b w k)

variable {n w : ℕ} {p : ℤ[X]} {a b : ℤ} {r : ℝ}

theorem initial (h : Piece (liftZ p) a b r) (n : ℕ) (hw : (b:ℝ)-a ≤ 2^w) :
    let x := start p a b w (startup n)
    (x:ℝ) ∈ Icc r (b:ℝ) ∧ Stage (rate n) (r-a) (x-r) 0 := by
  let t := locate (below p a b) w (startup n)
  have e := locate_bound (k:=startup n) (test h) (sub_pos.mpr h.left)
    ((sub_le_sub_right h.right _).trans hw)
  have hl : r-(a:ℝ) ≤ (t:ℝ) := e.elim And.left And.left
  let x := start p a b w (startup n)
  have he : (x:ℝ) = min (b:ℝ) ((a:ℝ)+t) := by simp [x,start,t]
  have hx : (x:ℝ) ≤ (a:ℝ)+t := he.le.trans (min_le_right _ _)
  refine ⟨⟨(le_min h.right (show r ≤ (a:ℝ)+t by linarith)).trans he.ge,he.le.trans (min_le_left _ _)⟩,?_⟩
  by_cases hm : (x:ℝ)-r ≤ 2
  · exact Or.inl hm
  have u : 2^(startup n)*((t:ℝ)-(r-a)-1) ≤ 2*(r-a) :=
    e.elim (fun g => False.elim (hm (by have z : (t:ℝ) - (r-a) ≤ 1 := g.2;linarith))) And.right
  have c : 16*(rate n:ℝ) ≤ 2^(startup n) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (16*rate n)).le
  have e₁ : 8*(rate n:ℝ)*((x:ℝ)-r) ≤ 2^(startup n)*((t:ℝ)-(r-a)-1) := by
    have g := mul_le_mul_of_nonneg_right c
      (show 0 ≤ (t:ℝ)-(r-a)-1 by linarith)
    apply le_trans _ g
    have j := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (rate n))
      (show 0 ≤ 2*((t:ℝ)-(r-a)-1)-((x:ℝ)-r) by linarith)
    linarith
  right
  change 2*(rate n:ℝ)*((x:ℝ)-r)*2^(2^0:ℕ) ≤ r-a
  norm_num
  linarith

theorem solver (h : Piece (liftZ p) a b r) (hd : p.natDegree ≤ n)
    (hw : (b:ℝ)-a ≤ 2^w) :
    |(refinePiece p a b w (startup n):ℝ) - r| ≤ 2 := by
  obtain ⟨hx,he⟩ := initial h n hw
  obtain ⟨lo,hi⟩ := accuracy h hd hx he hw
  rw [refinePiece,abs_of_nonneg (sub_nonneg.mpr lo)]
  exact hi

end SU8.Newton
