import SU8.ProxySymbols

/-! The five integral columns of Appendix C.2 and the squared
length of the input direction. The input coefficients are stored
in ascending powers of c. -/
open Polynomial SU8.PolarPolynomial SU8.Weight SU8.SpinChart
open SU8.ProxySymbols SU8.GaussianPoly SU8.IntegralResidual
noncomputable section
namespace SU8.CoreEquations
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

variable {R S : Type} [CommRing R] [CommRing S]

def values (O : Signals (G R)) := realPart (build O)

def lengthSq (O : Signals (G R)) : Two R :=
  (normSq (direction (inject R ∘ tx O) (inject R ∘ tz O) (zz R) (xx R))).a

def core (O : Signals (G R)) : Data R :=
  let a := values O
  ⟨a.b.coeff,a.p₀.coeff,a.p₁.coeff,a.q.coeff⟩

def squared (O : Signals (G R)) : Two R :=
  let a := values O
  a.p₀^2-a.q*a.p₁^2

theorem length_bound (O : Signals (G R)) : (axes R).has (2,0) (lengthSq O) := by
  have hz : (rule R).has (0,1) (zz R) := ⟨z_bound,(axes R).zero _⟩
  have hc : (rule R).has (1,-1) (xx R) := ⟨c_bound,(axes R).zero _⟩
  exact (norm_weight (inject R) (rule R) injected hz hc (tx O) (tz O)).1

theorem square_bound (O : Signals (G R)) : (axes R).has (72,66) (squared O) := by
  have h := real_bound O
  have rhs := (axes R).mul h.q ((axes R).pow 2 h.p₁)
  exact (axes R).sub ((axes R).pow 2 h.p₀) rhs

theorem marker_identity (O : Signals (G R)) : IntegralResidual.marker (core O) = squared O := by
  have h := real_bound O
  simp only [IntegralResidual.marker,core,squared,values,repack h.p₀,repack h.q,repack h.p₁]

theorem length_at (O : Signals (G R)) (φ : R →+* S) (i : S) (hi : i^2 = -1) (s t : S) :
    let v := fun y : S => fun h : y^2 = -1 =>
      let U := change (character φ y h) O
      normSq (direction (tx U) (tz U) s t)
    2 * points φ s t (lengthSq O) = v i hi + v (-i) (by rw [neg_sq,hi]) := by
  let a := normSq (direction (inject R ∘ tx O) (inject R ∘ tz O) (zz R) (xx R))
  have pair : 2 * points φ s t a.a =
      character (points φ s t) i hi a +
        character (points φ s t) (-i) (by rw [neg_sq,hi]) a := by
    rw [char_val,char_val];ring
  have eq (y : S) (h : y^2 = -1) :
      character (points φ s t) y h a = normSq
        (direction (tx (change (character φ y h) O)) (tz (change (character φ y h) O)) s t) := by
    let ψ := character (points φ s t) y h
    have hm : ψ.comp (inject R) = character φ y h := by
      unfold ψ
      rw [inject,char_comp,points_comp]
    have m (x : Vec (G R)) : ψ ∘ (inject R ∘ x) = character φ y h ∘ x := by
      rw [← hm];rfl
    have n (x : Vec (G (Two R))) : ψ (normSq x) = normSq (ψ ∘ x) := by
      simp only [normSq,map_sum,map_pow,Function.comp_apply]
    change ψ (normSq _) = _
    rw [n,direction_map,m,m,tx_map,tz_map]
    simp only [ψ,zz,xx,char_inc,points_z,points_c]
  exact pair.trans (congrArg₂ (· + ·) (eq i hi) (eq (-i) (by rw [neg_sq,hi])))

theorem polynomial_point (φ : R →+* S) (s t : S) (p : Two R) :
    points φ s t p = eval t (p.map (eval₂RingHom φ s)) := by
  rw [eval_map]
  rfl

theorem row_point (φ : R →+* S) (s t : S) (p : Two R) {m : ℕ} (h : p.natDegree ≤ m) :
    points φ s t p = ∑ i ∈ Finset.range (m+1), eval₂RingHom φ s (p.coeff i)*t^i :=
  eval₂_eq_sum_range' (eval₂RingHom φ s) (Nat.lt_succ_of_le h) t

end SU8.CoreEquations
