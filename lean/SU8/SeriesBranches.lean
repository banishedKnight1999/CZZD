import SU8.SeriesOrders

/-! The two exceptional fibers in Appendix C.2. We separate the
construction of branch expansions from their algebraic consequences.
Neither division nor an order of the projected numerator is an input. -/
open Matrix PowerSeries SU8.GramDrop SU8.BranchOrders
noncomputable section
namespace SU8.BranchSeries
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

/-- Reversal on the invertible branch, after clearing det K. -/
def RegularMarker (f : S) (j : ℕ) : Prop :=
  ∃ (a d : S) (N : M S), at0 d ≠ 0 ∧ order a = ↑j ∧ RankOne N ∧ d^3*f = a^3*G N

def sym (A B : M S) : M S :=
  c (1/2) • ((A*B-B*A)+(A*B-B*A)ᵀ)

def ZeroAt (A : M S) := ∀ i j, at0 (A i j) = 0
def SingularMarker (f : S) := ∃ A B, ZeroAt A ∧ ZeroAt B ∧ f = (sym A B).det

theorem RegularMarker.floor {f : S} {j : ℕ} (h : RegularMarker f j) :
    (↑(3*j+2 : ℕ) : ℕ∞) ≤ order f := by
  obtain ⟨_,_,_,hd,ha,r,e⟩ := h
  exact marker_order hd ha r e

theorem paired_entries {A B : M S} (a : ZeroAt A) (b : ZeroAt B) (i j : Fin 3) :
    t^2 ∣ (A*B) i j := by
  rw [mul_apply,sq]
  exact Finset.dvd_sum fun k _ =>
    mul_dvd_mul (X_dvd_iff.mpr (a i k)) (X_dvd_iff.mpr (b k j))

theorem SingularMarker.floor {f : S} (h : SingularMarker f) :
    (↑(6:ℕ) : ℕ∞) ≤ order f := by
  obtain ⟨A,B,a,b,rfl⟩ := h
  apply singular_order
  intro i j
  have h₀ (i j) : t^2 ∣ (A*B-B*A) i j :=
    dvd_sub (paired_entries a b i j) (paired_entries b a i j)
  exact dvd_mul_of_dvd_right (dvd_add (h₀ i j) (h₀ j i)) _

/-- The four products use determinants in block order 11,12,21,22.
The two implications are the resultant evaluations at the two columns. -/
def BlockProducts (y : ℂ) : Prop :=
  ∃ a b c d : ℂ, a*d = 0 ∧ b*c = 0 ∧ c*d = 0 ∧ a*b = 0 ∧
    (a = 0 → c = 0 → y = 0) ∧ (b = 0 → d = 0 → y = 0)

theorem BlockProducts.vanish {y : ℂ} (h : BlockProducts y) : y = 0 := by
  obtain ⟨a,b,c,d,p,q,r,s,l,k⟩ := h
  rcases mul_eq_zero.mp p with ha|hd
  · rcases mul_eq_zero.mp r with hc|hd
    · exact l ha hc
    · rcases mul_eq_zero.mp q with hb|hc
      · exact k hb hd
      · exact l ha hc
  · rcases mul_eq_zero.mp s with ha|hb
    · rcases mul_eq_zero.mp q with hb|hc
      · exact k hb hd
      · exact l ha hc
    · exact k hb hd

structure Models (p a b q e : P) : Prop where
  atE : ∀ z, e.eval z = 0 → ∃ w u f : S,
    at0 w = 0 ∧ order w = ↑(1:ℕ) ∧ at0 u ≠ 0 ∧
    f ∣ u * along z w p ∧ RegularMarker f 0
  atQ : ∀ z, q.eval z = 0 → ∃ w u f g : S,
    at0 w = 0 ∧ order w = ↑(2:ℕ) ∧ at0 u ≠ 0 ∧
    f*g ∣ u * along z w p ∧
    ((RegularMarker f 2 ∧ RegularMarker g 2) ∨
      (SingularMarker f ∧ SingularMarker g ∧ BlockProducts (a.eval z) ∧ BlockProducts (b.eval z)))

theorem Models.orders {p a b q e : P} (m : Models p a b q e) (hp : p ≠ 0) :
    Local p a b q e := by
  constructor
  · intro z hz
    obtain ⟨w,u,f,hw,hr,hu,he,hf⟩ := m.atE z hz
    have h := product_order hp hu hw hr (g:=1) (z:=z) (by rw [mul_one];exact he)
      hf.floor (k:=0) (by simp)
    omega
  · intro z hz
    obtain ⟨w,u,f,g,hw,hr,hu,he,hfg⟩ := m.atQ z hz
    rcases hfg with ⟨hf,hg⟩|⟨hf,hg,ha,hb⟩
    · left
      have h := product_order hp hu hw hr he hf.floor hg.floor
      omega
    · right
      have h := product_order hp hu hw hr he hf.floor hg.floor
      exact ⟨by omega,ha.vanish,hb.vanish⟩

end SU8.BranchSeries
