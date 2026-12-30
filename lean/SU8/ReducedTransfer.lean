import SU8.IntegralTransfer
import SU8.BranchOrders

/-! Appendix C.2. Transfer of the checked residue data, starting with
integral representatives of the factors rather than a supplied quotient.
The local vanishing orders are separate hypotheses so the analytic
branch analysis can be audited independently of polynomial arithmetic. -/
open Polynomial SU8.Residue SU8.Residue.Code SU8.ResidueData
open SU8.PaperCertificate SU8.BranchOrders SU8.IntegralTransfer
noncomputable section
namespace SU8.ReducedTransfer
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

abbrev modP := Int.castRingHom K

structure Source where
  p : ℤ[X]
  a : ℤ[X]
  b : ℤ[X]
  q : ℤ[X]
  e : ℤ[X]

def Source.data (s : Source) : Algorithm.Data ℚ :=
  ⟨s.p.map rat,(s.a*s.b).map rat,s.q.map rat,s.e.map rat⟩
def Source.den (s : Source) := s.q^8 * s.e^2
def Source.num (s : Source) := s.p * (s.a*s.b)
/-- The two quartic resultants are conjugates. Their product
has integral coefficients even when the factors are complex. -/
def Source.orders (s : Source) :=
  ∃ a b : ℂ[X], a*b = extC ((s.a*s.b).map rat) ∧
    Local (extC (s.p.map rat)) a b (extC (s.q.map rat)) (extC (s.e.map rat))

/-- Representatives are scaled to the common residues. No hypothesis
on the degree, coefficients or coprimality of the quotient is used. -/
structure Agrees (s : Source) : Prop where
  p : s.p.map modP = anchor.P
  a : (s.a*s.b).map modP = anchor.A
  q : s.q.map modP = anchor.Q
  e : s.e.map modP = anchor.E
  dp : s.p.natDegree ≤ 630
  da : (s.a*s.b).natDegree ≤ 24
  dq : s.q.natDegree ≤ 36
  de : s.e.natDegree ≤ 36

variable {s : Source}

theorem profile {r : ℤ[X]} {f : K[X]} {m : ℕ}
    (he : r.map modP = f) (hu : r.natDegree ≤ m) (hd : f.natDegree = m) (hn : f ≠ 0) :
    modP r.leadingCoeff ≠ 0 ∧ (r.map rat).natDegree = m ∧ r.map rat ≠ 0 := by
  have hh : (r.map modP).natDegree = m := he ▸ hd
  have l := lead modP r (by rw [he]; exact hn) (hh.symm ▸ hu)
  rw [natDegree_map_of_leadingCoeff_ne_zero _ l] at hh
  refine ⟨l,?_,?_⟩
  · rwa [natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
  · intro a
    have b := Polynomial.map_injective rat (IsFractionRing.injective ℤ ℚ)
      (a.trans (Polynomial.map_zero rat).symm)
    rw [b,leadingCoeff_zero,map_zero] at l
    exact l rfl

theorem Agrees.product (h : Agrees s) : (s.q*s.e).map modP = (L R).value := by
  rw [Polynomial.map_mul,h.q,h.e,← product_R,Code.eval_mul];rfl

theorem Agrees.leading (h : Agrees s) :
    modP s.num.leadingCoeff ≠ 0 ∧ modP s.den.leadingCoeff ≠ 0 ∧
      modP (s.q*s.e).leadingCoeff ≠ 0 := by
  obtain ⟨np,na,nq,ne⟩ := Algorithm.nonzero checked_factors
  have p := (profile h.p h.dp checked_factors.degP np).1
  have a := (profile h.a h.da checked_factors.degA na).1
  have q := (profile h.q h.dq checked_factors.degQ nq).1
  have e := (profile h.e h.de checked_factors.degE ne).1
  rw [leadingCoeff_mul,map_mul] at a
  unfold Source.num Source.den
  simp only [leadingCoeff_mul,leadingCoeff_pow,map_mul,map_pow]
  exact ⟨mul_ne_zero p a,mul_ne_zero (pow_ne_zero 8 q) (pow_ne_zero 2 e),mul_ne_zero q e⟩

theorem Agrees.simple (h : Agrees s) :
    (s.q.map rat * s.e.map rat).Separable := by
  rw [← Polynomial.map_mul]
  change IsCoprime _ (derivative _)
  rw [derivative_map]
  apply lift_coprime _ _ modP h.leading.2.2
  rw [← derivative_map,h.product,← Code.eval_der]
  exact coprime_R_d_R

theorem Agrees.factors (h : Agrees s) (o : s.orders) : Algorithm.Factors s.data := by
  obtain ⟨np,na,nq,ne⟩ := Algorithm.nonzero checked_factors
  obtain ⟨_,dp,p⟩ := profile h.p h.dp checked_factors.degP np
  obtain ⟨_,da,a⟩ := profile h.a h.da checked_factors.degA na
  obtain ⟨_,dq,q⟩ := profile h.q h.dq checked_factors.degQ nq
  obtain ⟨_,de,e⟩ := profile h.e h.de checked_factors.degE ne
  obtain ⟨x,y,hxy,ho⟩ := o
  have hn : x*y ≠ 0 := hxy.symm ▸ (show extC ((s.a*s.b).map rat) ≠ 0 from Polynomial.map_ne_zero a)
  have sep : (extC (s.q.map rat) * extC (s.e.map rat)).Separable := by
    unfold extC
    rw [← Polynomial.map_mul]
    exact h.simple.map
  obtain ⟨first,second⟩ := BranchOrders.divide (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
    (Polynomial.map_ne_zero q) (Polynomial.map_ne_zero e) (Polynomial.map_ne_zero p) sep ho
  rw [hxy] at second
  refine ⟨dp,da,dq,de,?_,?_⟩
  · rw [← map_dvd_map' (algebraMap ℚ ℂ)]
    simpa only [Source.data,Polynomial.map_mul,Polynomial.map_pow,extC] using first
  · rw [← map_dvd_map' (algebraMap ℚ ℂ)]
    simpa only [Algorithm.denominator,Source.data,Polynomial.map_mul,Polynomial.map_pow,extC] using second

theorem Agrees.grid (h : Agrees s) (i : ℕ) (hi : i ≤ 294) :
    eval (i : ℚ) (Algorithm.denominator s.data) ≠ 0 := by
  have hn := lift_grid (s.q*s.e) (u:=1) one_ne_zero (by rw [map_one,one_mul,h.product]) hi
  have hh : eval (i : ℚ) ((s.q*s.e).map rat) ≠ 0 := by
    have a := rat_ne hn
    rw [← eval₂_at_apply,← Polynomial.eval_map] at a
    simpa using a
  rw [Polynomial.map_mul,Polynomial.eval_mul] at hh
  simp only [Algorithm.denominator, Source.data,Polynomial.eval_mul,Polynomial.eval_pow]
  exact mul_ne_zero (pow_ne_zero 8 (left_ne_zero_of_mul hh)) (pow_ne_zero 2 (right_ne_zero_of_mul hh))

theorem Agrees.coprime (h : Agrees s) (o : s.orders) (w : ℤ[X])
    (hw : IsCoprime (Algorithm.reduced anchor) (derivative (Algorithm.reduced anchor) * w.map modP)) :
    IsCoprime (Algorithm.reduced s.data) (derivative (Algorithm.reduced s.data) * w.map rat) := by
  refine scaled_coprime modP h.leading.1 h.leading.2.1 ?_ ?_ hw
  · simp only [Source.den,Source.num,Polynomial.map_mul,Polynomial.map_pow]
    have a := Algorithm.exact_division (h.factors o)
    simpa only [Source.data,Algorithm.denominator,Polynomial.map_mul] using a
  · rw [Source.num,Source.den,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_pow,h.p,h.a,h.q,h.e]
    exact Algorithm.exact_division checked_factors

theorem Agrees.regular (h : Agrees s) (o : s.orders) :
    IsCoprime (Algorithm.reduced s.data) (derivative (Algorithm.reduced s.data)*s.data.A) := by
  apply h.coprime o (s.a*s.b)
  rw [h.a,checked_quotient,← Code.eval_der]
  exact coprime_S_d_S.mul_right coprime_S_AA

theorem Agrees.exclude (h : Agrees s) (o : s.orders) (w : ℤ[X]) (hw : w.map modP = excludedS) :
    IsCoprime (Algorithm.reduced s.data) (derivative (Algorithm.reduced s.data)*w.map rat) := by
  apply h.coprime o w
  rw [hw]
  exact checked_projection.2.2.2.2

theorem Agrees.result (h : Agrees s) (o : s.orders) :
    let d := s.data
    (Algorithm.intermediate d).natDegree = 342 ∧
    (Algorithm.reduced d).natDegree = 294 ∧
    Algorithm.reduced d = Lagrange.interpolate (Finset.range 295) (fun i : ℕ => (i : ℚ))
      (fun i => eval (i : ℚ) d.P * eval (i : ℚ) d.A / eval (i : ℚ) (Algorithm.denominator d)) ∧
    IsCoprime (Algorithm.reduced d) (derivative (Algorithm.reduced d) * d.A) :=
  ⟨Algorithm.intermediate_degree (h.factors o),Algorithm.exact_degree (h.factors o),
   Algorithm.interpolation (h.factors o) h.grid,h.regular o⟩

end SU8.ReducedTransfer
