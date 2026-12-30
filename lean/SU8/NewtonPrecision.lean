import SU8.NewtonInteger

/-! A logarithmic number of integer steps suffices. The invariant
measures the distance in grid units. A distance at most two needs
no further reduction. -/
open Polynomial Set
namespace SU8.Newton
set_option maxHeartbeats 1000000

def rounds (w : ℕ) := Nat.log 2 w + 1
noncomputable def solve (w : ℕ) (p : ℤ[X]) (a x : ℤ) := iterate p a x (rounds w)

noncomputable section

def Stage (C D E : ℝ) (i : ℕ) := E ≤ 2 ∨ 2*C*E*2^(2^i:ℕ) ≤ D

theorem advance {C D E F : ℝ} {i : ℕ} (hc : 0 < C) (hd : 0 < D)
    (h : Stage C D E i) (hf : F ≤ E) (hq : (F-1)*D ≤ C*E^2) :
    Stage C D F (i+1) := by
  by_cases he : F ≤ 2
  · exact Or.inl he
  have e := Or.resolve_left h (by linarith)
  have hp : 0 ≤ E := by linarith
  have hk : F * D ≤ 2*C*E^2 := by nlinarith
  right
  rw [pow_succ 2 i,pow_mul]
  apply le_of_mul_le_mul_right _ hd
  calc
    _ = (F*D)*(2*C*(2^(2^i:ℕ))^2) := by ring
    _ ≤ (2*C*E^2)*(2*C*(2^(2^i:ℕ))^2) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = (2*C*E*2^(2^i:ℕ))^2 := by ring
    _ ≤ D*D := by rw [← sq];exact pow_le_pow_left₀ (by positivity) e 2

variable {n w : ℕ} {p : ℤ[X]} {a b x : ℤ} {r : ℝ}

theorem progress (h : Piece (liftZ p) a b r) (hd : p.natDegree ≤ n)
    (hx : (x:ℝ) ∈ Icc r (b:ℝ)) (h₀ : Stage (rate n) (r-a) (x-r) 0) (i : ℕ) :
    (iterate p a x i:ℝ) ∈ Icc r (b:ℝ) ∧ Stage (rate n) (r-a) (iterate p a x i-r) i := by
  induction i with
  | zero => exact ⟨hx,h₀⟩
  | succ i ih =>
    obtain ⟨hm,hs⟩ := rounded h hd ih.1
    rw [iterate]
    refine ⟨⟨hm.1,hm.2.trans ih.1.2⟩,advance ?_ (sub_pos.mpr h.left) ih.2
      (sub_le_sub_right hm.2 _) hs⟩
    exact_mod_cast (show 0 < rate n from rate_pos n)

theorem accuracy (h : Piece (liftZ p) a b r) (hd : p.natDegree ≤ n)
    (hx : (x:ℝ) ∈ Icc r (b:ℝ)) (h₀ : Stage (rate n) (r-a) (x-r) 0)
    (hw : (b:ℝ)-a ≤ 2^w) : r ≤ solve w p a x ∧ (solve w p a x:ℝ) - r ≤ 2 := by
  obtain ⟨hu,he⟩ := progress h hd hx h₀ (rounds w)
  rw [solve]
  refine ⟨hu.1,?_⟩
  rcases he with e|e
  · exact e
  have h₁ : 1 ≤ (rate n:ℝ) := by exact_mod_cast rate_pos n
  have h₂ : (2:ℝ)^w ≤ 2^(2^(rounds w):ℕ) :=
    pow_le_pow_right₀ (by norm_num) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le
  by_contra! bad
  have h₃ : 1 < 2*(rate n:ℝ)*((iterate p a x (rounds w):ℝ)-r) := by nlinarith
  have h₄ := lt_mul_of_one_lt_left (by positivity : (0:ℝ) < 2^(2^(rounds w):ℕ)) h₃
  linarith [h.right]

end
end SU8.Newton
