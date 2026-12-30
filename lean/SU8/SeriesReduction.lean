import SU8.AnalyticMarker

/-! Vanishing orders from the two rank estimates, the lifted
equations and the block identities. -/
open Polynomial SU8.BranchSeries SU8.PolarFactors SU8.PolarPolynomial
open SU8.BranchFiber SU8.BranchResultant SU8.Holomorphic
noncomputable section
namespace SU8.Exceptional.Data
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000

variable {r : Exceptional.Data} {a b : P} {z : ℂ} {w x : S}

def Coordinates (r : Exceptional.Data) (a b : P) : Prop :=
  ∀ z w x, r.Lift z w x → curve r.q z w x ≠ 0 → curve r.d z w x ≠ 0 →
    ∃ (K J : M 4 S) (s i u : S),
      (∃ ω, ω^2 = square (c z+w) ∧ u = (ω*scale S^4)^3) ∧
      i^2 = -1 ∧ at0 u ≠ 0 ∧ Sheet K J s (curve r.q z w x) ∧
      curve r.d z w x = s^2-4*curve r.q z w x ∧
      (∀ ρ, ρ^2 = curve r.q z w x → test i K J s ρ = u*r.factor z w x ρ) ∧
      (at0 (curve r.q z w x) = 0 → at0 K.det = 0 → at0 J.det = 0 →
        BlockProducts (eval z a) ∧ BlockProducts (eval z b))

theorem nonzero_curve (h : r.Good) (v : r.Lift z w x) (hw : w ≠ 0)
    {g : B} (hg : g.natDegree ≤ 4) (hn : proj 3 4 r.b g ≠ 0) :
    curve g z w x ≠ 0 := by
  intro he
  have d := contribution h.cubic hg v.cubic
  rw [he,zero_dvd_iff] at d
  have ord := along_order hn z v.centre
  rw [d,PowerSeries.order_zero] at ord
  have lt := PowerSeries.order_finite_iff_ne_zero.mpr hw
  rw [← ENat.coe_toNat lt.ne, ← ENat.coe_mul] at ord
  exact (ENat.coe_lt_top _).ne ord.symm

structure AnalyticModels (r : Exceptional.Data) (a b : P) : Prop where
  atE : ∀ z, r.E.eval z = 0 → ∃ u f : S,
    Converges u ∧ Converges f ∧ at0 u ≠ 0 ∧
    f ∣ u * along z t r.Z ∧ RegularMarker f 0
  atQ : ∀ z, r.Q.eval z = 0 → ∃ w u f g : S,
    Converges w ∧ Converges u ∧ Converges f ∧ Converges g ∧
    at0 w = 0 ∧ PowerSeries.order w = ↑(2:ℕ) ∧ at0 u ≠ 0 ∧
    f*g ∣ u * along z w r.Z ∧
    ((RegularMarker f 2 ∧ RegularMarker g 2) ∨
      (SingularMarker f ∧ SingularMarker g ∧ BlockProducts (a.eval z) ∧ BlockProducts (b.eval z)))

theorem analytic_models (h : r.Good) (c : r.Coordinates a b) :
    r.AnalyticModels a b := by
  constructor
  · intro z hz
    obtain ⟨_,k⟩ := Holomorphic.join h (z := z) (by rw [eval_mul,hz,mul_zero])
    obtain ⟨_,v,l⟩ := k.atE h hz
    have hv := l.path.1
    have hd := l.repeated
    have ht : t ≠ 0 := PowerSeries.X_ne_zero
    obtain ⟨K,J,s,i,u,⟨ω,hω,rfl⟩,hi,hu,o,e,p,_⟩ := c z t v hv
      (nonzero_curve h hv ht h.degreeQ h.simple.of_mul_left.ne_zero)
      (nonzero_curve h hv ht h.degreeD h.simple.of_mul_right.ne_zero)
    rw [e] at hd
    obtain ⟨ρ,f,hr,hf,_,_,hk⟩ := l.chosen o hi hd
    have ha := l.path.prefactor hω
    refine ⟨_,test i K J s ρ,ha,?_,hu,?_,hk⟩
    · rw [p ρ hr]
      exact ha.mul (l.path.marker hf)
    · rw [p ρ hr]
      exact mul_dvd_mul_left _ (dvd_trans (dvd_mul_right _ _) (h.paired hv hr))
  · intro z hz
    obtain ⟨_,k⟩ := Holomorphic.join h (z := z) (by rw [eval_mul,hz,zero_mul])
    obtain ⟨_,w,v,_,l⟩ := k.atQ h hz
    have hv := l.lifted.1
    have hd := l.distinct
    have hq : at0 (curve r.q z w v) = 0 := by rw [l.radical];simp [t]
    have ho : PowerSeries.order (curve r.q z w v) = ↑(2:ℕ) := by
      rw [l.radical,PowerSeries.order_X_pow]
    have ht : w ≠ 0 := by
      intro bad
      have a₀ := l.order
      rw [bad,PowerSeries.order_zero] at a₀
      exact (ENat.coe_lt_top 2).ne a₀.symm
    obtain ⟨K,J,s,i,u,⟨ω,hω,rfl⟩,hi,hu,o,e,p,f⟩ := c z w v hv
      (nonzero_curve h hv ht h.degreeQ h.simple.of_mul_left.ne_zero)
      (nonzero_curve h hv ht h.degreeD h.simple.of_mul_right.ne_zero)
    rw [e,map_sub,map_pow,map_mul,hq,mul_zero,sub_zero] at hd
    have hs : at0 s ≠ 0 := by intro hs;rw [hs] at hd;exact hd (by norm_num)
    have ha := l.lifted.prefactor hω
    have hr := l.radical.symm
    have hn : (-t)^2 = curve r.q z w v := by rw [neg_sq,hr]
    refine ⟨w,_,test i K J s t,test i K J s (-t),⟨_,l.lifted.2.1⟩,ha.mul ha,?_,?_,
      hv.centre,l.order,by rw [map_mul];exact mul_ne_zero hu hu,?_,?_⟩
    · rw [p t hr]
      exact ha.mul (l.lifted.marker variable_t)
    · rw [p (-t) hn]
      exact ha.mul (l.lifted.marker variable_t.neg)
    · rw [p t hr,p (-t) hn,mul_mul_mul_comm]
      exact mul_dvd_mul_left _ (h.paired hv hr)
    · rcases o.at_Q_cases hi PowerSeries.constantCoeff_X hr hs hq ho with hh|⟨hf,hg,hk,hj⟩
      · exact Or.inl hh
      · exact Or.inr ⟨hf,hg,f hq hk hj⟩

theorem AnalyticModels.orders (m : r.AnalyticModels a b) : Models r.Z a b r.Q r.E := by
  constructor
  · intro z hz
    obtain ⟨u,f,_,_,hu,hf,e⟩ := m.atE z hz
    exact ⟨t,u,f,PowerSeries.constantCoeff_X,by simp [t],hu,hf,e⟩
  · intro z hz
    obtain ⟨w,u,f,g,_,_,_,_,e⟩ := m.atQ z hz
    exact ⟨w,u,f,g,e⟩

theorem models (h : r.Good) (c : r.Coordinates a b) :
    Models r.Z a b r.Q r.E := (analytic_models h c).orders

end SU8.Exceptional.Data
