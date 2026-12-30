import SU8.CubicProduct
import SU8.AnalyticFiber

/-! Label the three simple roots at the center and continue all three to one
neighborhood. The degrees of the polynomials tested on them may drop. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber SU8.BranchResultant

abbrev Paths := Fin 3 → ℂ → ℂ

def DistinctAt (b : B) (z : ℂ) (r : Paths) (v : ℂ) : Prop :=
  eval (z+v) (b.coeff 3) ≠ 0 ∧ Function.Injective (fun i => r i v) ∧
    ∀ i, value b (z+v) (r i v) = 0

structure Three (b : B) (z : ℂ) (r : Paths) : Prop where
  degree : b.natDegree ≤ 3
  analytic : ∀ i, AnalyticAt ℂ (r i) 0
  near : ∀ᶠ v in 𝓝 0, DistinctAt b z r v

variable {b : B} {r : Paths}

theorem initial_roots (hb : b.natDegree ≤ 3) (hl : eval z (b.coeff 3) ≠ 0)
    (hj : eval z (proj 3 2 b (derivative b)) ≠ 0) :
    ∃ u : Fin 3 → ℂ, Function.Injective u ∧ ∀ i, value b z (u i) = 0 := by
  classical
  have hd : (derivative b).natDegree ≤ 2 :=
    (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hb 1)
  have hs : (face b z).Separable := by
    change IsCoprime (face b z) (derivative (face b z))
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ,face,derivative_map]
    intro a
    change value b z a ≠ 0 ∨ value (derivative b) z a ≠ 0
    exact or_iff_not_imp_left.mpr (fun h => avoid hb hd hj (not_not.mp h))
  have ht := top hb hl
  have e : Fintype.card (face b z).roots.toFinset = 3 := by
    have he := natDegree_eq_card_roots (IsAlgClosed.splits (face b z))
    rw [Polynomial.map_id] at he
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hs),← he,ht]
  let a := (Fintype.equivFinOfCardEq e).symm
  refine ⟨fun i => (a i).val,Subtype.val_injective.comp a.injective,fun i => ?_⟩
  exact (mem_roots hs.ne_zero).mp (Multiset.mem_toFinset.mp (a i).property)

theorem three (hb : b.natDegree ≤ 3) (hl : eval z (b.coeff 3) ≠ 0)
    (hj : eval z (proj 3 2 b (derivative b)) ≠ 0) : ∃ r, Three b z r := by
  obtain ⟨u,hi,hu⟩ := initial_roots hb hl hj
  have a (i) : ∃ f, AnalyticAt ℂ f 0 ∧ f 0 = u i ∧
      (∀ᶠ v in 𝓝 0, value b (z+v) (f v) = 0) := by
    have h₀ : at0 t = 0 := PowerSeries.constantCoeff_X
    obtain ⟨x,hx,ex⟩ := branch hb hj (hu i) h₀
    obtain ⟨f,_,h⟩ := cubic variable_t h₀ hb hj hx ex
    exact ⟨f,h⟩
  choose r hr he ha using a
  have e : ∀ᶠ v in 𝓝 0, eval (z+v) (b.coeff 3) ≠ 0 :=
    (variable_t.along z (b.coeff 3)).analytic.continuousAt.eventually_ne (by simpa using hl)
  have k : ∀ᶠ v in 𝓝 0, ∀ i j, r i v = r j v → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases d : i = j
    · exact Eventually.of_forall fun _ _ => d
    have aij : r i 0 - r j 0 ≠ 0 := sub_ne_zero.mpr (by rw [he,he];exact fun hij => d (hi hij))
    filter_upwards [((hr i).fun_sub (hr j)).continuousAt.eventually_ne aij] with v ne
    exact fun h => (ne (sub_eq_zero.mpr h)).elim
  refine ⟨r,hb,hr,?_⟩
  filter_upwards [e,k,eventually_all.mpr ha] with v hv kn h
  exact ⟨hv,fun {_ _} => kn _ _,h⟩

theorem Three.resultants (h : Three b z r) :
    ∀ᶠ v in 𝓝 0, ∀ (m : ℕ) (g : B), Even m → g.natDegree ≤ m →
      eval (z+v) (proj 3 m b g) = (eval (z+v) (b.coeff 3))^m *
        ∏ i, value g (z+v) (r i v) := by
  filter_upwards [h.near] with v hv
  intro m g hm hg
  change evalRingHom (z+v) _ = _
  rw [proj_map]
  have hl : (face b (z+v)).coeff 3 ≠ 0 := by rw [face,coeff_map];exact hv.1
  have t := product (b := face b (z+v)) (g := face g (z+v)) (natDegree_map_le.trans h.degree) hl hm
    (natDegree_map_le.trans hg) (u := fun i => r i v) hv.2.2 hv.2.1
  rw [face,coeff_map] at t
  exact t

end SU8.Holomorphic
