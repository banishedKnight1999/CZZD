import SU8.RealProjection

/-! The first projected vector is unique. Its coordinates
are computable for every nonzero subspace given by algebraic tests. -/
open Matrix SU8.Fiber SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
namespace SU8.RealBasis
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {n : ℕ} {x y z : V n} {P : V n → Prop}
theorem Preferred.unique (a : Preferred P x) (b : Preferred P y) : x = y := by
  obtain ⟨p,u,i,hi,zi,t⟩ := a
  obtain ⟨q,v,j,hj,zj,s⟩ := b
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.ne' (zj i h x p)).elim
  · subst j
    have k := s x p
    rw [dotProduct_comm] at k
    have g : x ⬝ᵥ y = 1 := by
      apply mul_left_cancel₀ (add_pos hi hj).ne'
      rw [add_mul,t y q,k,mul_one,add_comm]
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y x,u,v,g]
    ring
  exact (hj.ne' (zi j h y q)).elim

def select (P : V n → Prop) (h : Space P) (g : Active P) : V n := (h.first g).choose

theorem selected (h : Space P) (g : Active P) : Preferred P (select P h g) :=
  (h.first g).choose_spec

variable {D : Type} {F : Domain D}

theorem dot_cost {a b : D → V n} (x : Ok F a) (y : Ok F b) :
    Reg F (fun d => a d ⬝ᵥ b d) :=
  Reg.sum _ (w:=fun i d => a d i*b d i) fun i _ => (x.entry i).real.mul (y.entry i).real

theorem preferred_test {p : D → V n → Prop} (a : Formula F p) :
    Formula F (fun d => Preferred (p d)) := by
  intro J G e x t b
  have earlier (j : Fin n) : Formula G (fun i y => p (e i) y → y j = 0) := by
    intro L K r y h g
    exact (a (h.then_change t) g).imp ((g.entry j).real.eq (Reg.zero K))
  have pr (j : Fin n) : Formula G (fun i y => p (e i) y → x i j * (x i ⬝ᵥ y) = y j) := by
    intro L K r y h g
    have v := b.pull h
    exact (a (h.then_change t) g).imp
      (((v.entry j).real.mul (dot_cost v g)).eq (g.entry j).real)
  exact (a t b).and (((dot_cost b b).eq (Reg.one G)).and
    (Test.any (w:=fun j i => 0 < x i j ∧ (∀ k, k < j → ∀ y, p (e i) y → y k = 0) ∧
      ∀ y, p (e i) y → x i j * (x i ⬝ᵥ y) = y j) fun j =>
      ((Reg.zero G).lt (b.entry j).real).and ((Test.univ
        (w:=fun k i => k < j → ∀ y, p (e i) y → y k = 0)
        fun k => (Test.const G _).imp (earlier k).all_test).and (pr j).all_test)))

theorem select_cost {p : Samples → V n → Prop} (a : Formula live p)
    (h : ∀ d, Space (p d)) (g : ∀ d, Active (p d)) :
    Ok live (fun d => select (p d) (h d) (g d)) := by
  apply (preferred_test a).unique (selectable problem8)
  intro d y
  have e := selected (h d) (g d)
  exact ⟨fun w => w.unique e,fun r => r.symm ▸ e⟩

end SU8.RealBasis
