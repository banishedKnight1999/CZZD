import SU8.SourceForms

/-! The six residue comparisons use the same 655 nodes. Degree
bounds follow from the offsets of the input coefficients. -/
open Polynomial SU8.IntegralResidual SU8.ReducedTransfer SU8.ResultantDegree
open SU8.PaperCertificate SU8.Residue SU8.ResidueData SU8.PaperTests
open SU8.IntegralTransfer SU8.PolynomialProgram
noncomputable section
namespace SU8.SourceForms
local instance : Fact (Nat.Prime 1009) := ⟨SU8.Residue.prime⟩
set_option maxHeartbeats 1400000
set_option maxRecDepth 2400

def quarticSize (r : Quartic ℤ) := weighted 4 2 0 r.f ∧ weighted 4 1 0 r.g

structure Offsets (r : Form ℤ) : Prop where
  b : weighted 3 3 1 r.t.b
  z : weighted 72 66 1 (IntegralResidual.marker r.t).coeff
  q : weighted 4 4 1 r.t.q
  d : weighted 4 4 1 r.d
  p₁ : weighted 34 31 1 r.t.p₁
  left : quarticSize r.left
  right : quarticSize r.right

def Check (p : ℤ[X]) (a : K[X]) :=
  ∀ i : Fin 655, (p.map modP).eval (i.val:K) = a.eval (i.val:K)

structure Nodes (r : Form ℤ) : Prop where
  p : Check (pi r) anchor.P
  a : Check (aux r.left * aux r.right) anchor.A
  q : Check (q r) anchor.Q
  e : Check (e r) anchor.E
  leading : Check (r.t.b 3) (Residue.Code.L Lam).value
  linear : Check (linear r) (Residue.Code.L T1).value

theorem equality {p : ℤ[X]} {a : K[X]} {d : ℕ} (hd : d < 655)
    (h : p.natDegree ≤ d) (h₀ : a.natDegree = d) (e : Check p a) : p.map modP = a :=
  AnchorK.grid_unique (n:=655) (by decide) _ _ ((natDegree_map_le.trans h).trans_lt hd)
    (h₀.symm ▸ hd) e

theorem aux_degree {r : Quartic ℤ} (h : quarticSize r) : (aux r).natDegree ≤ 12 :=
  (natDegree_C_mul_le _ _).trans (quartic h.1 h.2)

variable {r : Form ℤ}

theorem profile (h : Offsets r) (c : Nodes r) : Agrees (source r) := by
  have p : (pi r).natDegree ≤ 630 := (natDegree_C_mul_le _ _).trans (cubic h.b h.z)
  have q₀ : (q r).natDegree ≤ 36 := (natDegree_C_mul_le _ _).trans (cubic h.b h.q)
  have e₀ : (e r).natDegree ≤ 36 := (natDegree_C_mul_le _ _).trans (cubic h.b h.d)
  have a : (aux r.left * aux r.right).natDegree ≤ 24 :=
    natDegree_mul_le.trans (Nat.add_le_add (aux_degree h.left) (aux_degree h.right))
  exact ⟨equality (by decide) p checked_factors.degP c.p,
    equality (by decide) a checked_factors.degA c.a,
    equality (by decide) q₀ checked_factors.degQ c.q,
    equality (by decide) e₀ checked_factors.degE c.e,p,a,q₀,e₀⟩

theorem scalar (h : Offsets r) (c : Nodes r) : (r.u:ℝ) ≠ 0 := by
  have a := (profile h c).p
  change (pi r).map modP = anchor.P at a
  have hn : pi r ≠ 0 := by
    intro z
    exact (Algorithm.nonzero checked_factors).1 (a.symm.trans (by rw [z,Polynomial.map_zero]))
  have b : r.u ≠ 0 := by
    intro he
    exact hn (by rw [pi,he,map_zero,zero_mul])
  exact_mod_cast b

theorem represents {p : ℤ[X]} {a : K[X]} (h : p.map modP = a) :
    Represents (p.map (Int.castRingHom ℝ)) a :=
  ⟨p,1,one_ne_zero,h,by rw [map_one,one_mul,integer_real]⟩

theorem project (m : ℕ) (f g : ℕ → ℤ[X]) (a b : ℕ → ℝ[X])
    (ha : Polynomial.map (Int.castRingHom ℝ) ∘ f = a)
    (hb : Polynomial.map (Int.castRingHom ℝ) ∘ g = b) :
    (det 3 m f g).map (Int.castRingHom ℝ) = (SU8.Elimination.syl 3 m a b).det := by
  subst a b
  exact det_map _ _ _ _ _

theorem scale_project (m : ℕ) (k : ℤ) (f g : ℕ → ℤ[X]) (a b : ℕ → ℝ[X])
    (ha : Polynomial.map (Int.castRingHom ℝ) ∘ f = a)
    (hb : Polynomial.map (Int.castRingHom ℝ) ∘ g = b) :
    (C k * det 3 m f g).map (Int.castRingHom ℝ) = C (k:ℝ) * (SU8.Elimination.syl 3 m a b).det := by
  rw [Polynomial.map_mul,Polynomial.map_C,project m f g a b ha hb]
  rfl

theorem coherent (h : Offsets r) (c : Nodes r) :
    Coherent (IntegralResidual.real r.t) (source r) (r.u:ℝ) := by
  have e₀ := equality (d:=6) (by decide) (h.b 3 le_rfl) Lam_profile.1 c.leading
  have e₁ : (linear r).map modP = (Residue.Code.L T1).value := equality (d:=297) (by decide) (cubic h.b h.p₁) T1_profile.1 c.linear
  refine ⟨scalar h c,?_,represents e₀,?_⟩
  · change ((pi r).map rat).map inc = _
    have hg : Polynomial.map (Int.castRingHom ℝ) ∘ (IntegralResidual.marker r.t).coeff =
        PaperTests.g (IntegralResidual.real r.t) := by
      have hm := change_marker (Int.castRingHom ℝ) r.t
      funext i
      exact (coeff_map _ _).symm.trans (congrArg (fun p : (ℝ[X])[X] => p.coeff i) hm)
    exact (integer_real (pi r)).symm.trans
      (scale_project 72 r.u r.t.b (IntegralResidual.marker r.t).coeff (IntegralResidual.real r.t).b
        (PaperTests.g (IntegralResidual.real r.t)) rfl hg)
  · have e := project 34 r.t.b r.t.p₁ (IntegralResidual.real r.t).b (IntegralResidual.real r.t).p₁ rfl rfl
    exact (congrArg (fun p => Represents p (Residue.Code.L T1).value) e).mp (represents e₁)

end SU8.SourceForms
