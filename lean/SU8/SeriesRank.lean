import SU8.SeriesMarker

/-! Orders on the repeated and zero Gram eigenvalue fibers.
All rank tests are made on the constant terms of the lifted matrices. -/
open Matrix SU8.PolarPolynomial SU8.QuadraticFour SU8.BranchSeries
noncomputable section
namespace SU8.PolarFactors
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000

variable {s q i ρ : S} {K J D : M 4 S}

theorem at_sq (h : Law D s q) :
    at0.mapMatrix D * at0.mapMatrix D = at0 s • at0.mapMatrix D - at0 q • (1 : M 4 ℂ) := by
  rw [← map_mul,h.sq,map_sub,smul_map,smul_map,map_one]

theorem at_trace (h : Law D s q) : (at0.mapMatrix D).trace = 2*at0 s := by
  rw [← trace_map,h.tr,map_mul,map_ofNat]

theorem at_L (K J : M 4 S) (s ρ : S) :
    at0.mapMatrix (L K J s ρ) = at0.mapMatrix K *
      ((at0 s + at0 ρ) • (1:M 4 ℂ)-at0.mapMatrix (J*K)) := by
  rw [L,map_mul,map_sub,smul_map,map_add,map_one]

theorem Sheet.at_E (h : Sheet K J s q) (hi : i^2 = -1)
    (hne : at0 q ≠ 0) (hd : at0 (s^2-4*q) = 0) :
    ∃ ρ, ρ^2 = q ∧ at0 ρ = -at0 s/2 ∧ RegularMarker (test i K J s ρ) 0 := by
  rw [map_sub,map_pow,map_mul,map_ofNat] at hd
  have he : (-at0 s/2)^2 = at0 q := by linear_combination hd/4
  obtain ⟨a,ha,e⟩ := LocalSeries.square he hne
  have hdet := congrArg at0 h.left.constant
  rw [det_mul,map_mul,map_pow] at hdet
  have hk : at0 K.det ≠ 0 := right_ne_zero_of_mul (hdet.symm ▸ pow_ne_zero 2 hne)
  refine ⟨a,e,ha,h.regular hi e hk ?_ (unit_order hne)⟩
  rw [at_L,ha]
  apply (rank_mul_le_right _ _).trans
  exact rank_at_e (at_sq h.left) (by ring) (by rw [← he];ring)

theorem Sheet.at_Q (h : Sheet K J s q) (hr : at0 ρ = 0)
    (hs : at0 s ≠ 0) (hq : at0 q = 0) :
    (at0.mapMatrix (L K J s ρ)).rank ≤ 2 ∧
    (at0 K.det = 0 → (at0.mapMatrix (L K J s ρ)).rank ≤ 1) := by
  have hd := at_sq h.left
  rw [hq,zero_smul,sub_zero] at hd
  rw [at_L,hr,add_zero]
  refine ⟨(rank_mul_le_right _ _).trans (rank_at_q hd (at_trace h.left) hs),?_⟩
  intro hk
  rw [RingHom.map_det] at hk
  exact singular_rank (map_mul at0.mapMatrix J K) hk hd (at_trace h.left) hs

theorem Sheet.at_Q_cases (h : Sheet K J s q) (hi : i^2 = -1)
    (hr : at0 ρ = 0) (he : ρ^2 = q) (hs : at0 s ≠ 0) (hq : at0 q = 0)
    (ho : PowerSeries.order q = ↑(2:ℕ)) :
    (RegularMarker (test i K J s ρ) 2 ∧ RegularMarker (test i K J s (-ρ)) 2) ∨
    (SingularMarker (test i K J s ρ) ∧ SingularMarker (test i K J s (-ρ)) ∧
      at0 K.det = 0 ∧ at0 J.det = 0) := by
  have hn : at0 (-ρ) = 0 := by rw [map_neg,hr,neg_zero]
  have en : (-ρ)^2 = q := by rw [neg_sq,he]
  by_cases hk : at0 K.det = 0
  · by_cases hj : at0 J.det = 0
    · exact Or.inr ⟨singular hi ((h.at_Q hr hs hq).2 hk) ((h.swap.at_Q hr hs hq).2 hj),
        singular hi ((h.at_Q hn hs hq).2 hk) ((h.swap.at_Q hn hs hq).2 hj),hk,hj⟩
    · left
      constructor <;> apply reverse_regular <;> rw [← test_swap]
      · exact h.swap.regular hi he hj (h.swap.at_Q hr hs hq).1 ho
      · exact h.swap.regular hi en hj (h.swap.at_Q hn hs hq).1 ho
  · exact Or.inl ⟨h.regular hi he hk (h.at_Q hr hs hq).1 ho,
      h.regular hi en hk (h.at_Q hn hs hq).1 ho⟩

end SU8.PolarFactors
