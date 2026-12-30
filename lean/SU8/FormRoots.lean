import SU8.RealDomain

/-! Specialize to the actual degree and divide by the
leading coefficient. All real roots are covered by finitely many
fast registers even when coefficients satisfy extra identities. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}
open SU8.Circuit
variable {S : Stage}

abbrev Candidate (S : Stage) := Points S → ℝ
variable {p : Points S → ℝ[X]}

theorem Form.atDegree (h : Form (online S) p) (n : ℕ) :
    ∃ s : Finset (Candidate S), (∀ f ∈ s, Reg (online S) f) ∧
      ∀ d x, p d ≠ 0 → (p d).natDegree = n → (p d).eval x = 0 → ∃ f ∈ s, f d = x := by
  let c : Fin n → Values S := fun j i x => (p ⟨i,x⟩).coeff j.val / (p ⟨i,x⟩).coeff n
  have g (j : Fin n) : A S (c j) := online_iff.mp ((h.coeff j.val).div (h.coeff n))
  obtain ⟨u,b,e⟩ := Covers.monic c g
  let z : Values S → Candidate S := fun y d => y d.1 d.2
  refine ⟨u.image z,?_,?_⟩
  · intro f hf
    obtain ⟨y,v,rfl⟩ := Finset.mem_image.mp hf
    exact b y v
  rintro ⟨i,x⟩ a v w t
  obtain ⟨y,r,k⟩ := e i x a (degree_normal v w t)
  exact ⟨z y,Finset.mem_image_of_mem _ r,k⟩

theorem Form.online_roots (h : Form (online S) p) :
    ∃ s : Finset (Candidate S), (∀ f ∈ s, Reg (online S) f) ∧
      ∀ d x, p d ≠ 0 → (p d).eval x = 0 → ∃ f ∈ s, f d = x := by
  obtain ⟨m,g⟩ := h.bound
  choose u a e using h.atDegree
  refine ⟨(Finset.range (m+1)).biUnion u,?_,?_⟩
  · intro f hf
    obtain ⟨n,_,v⟩ := Finset.mem_biUnion.mp hf
    exact a n f v
  intro d x v w
  obtain ⟨f,hf,r⟩ := e _ d x v rfl w
  exact ⟨f,Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le (g d)),hf⟩,r⟩

end SU8.SignTable
