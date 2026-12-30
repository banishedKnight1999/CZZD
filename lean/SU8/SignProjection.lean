import SU8.SignCells

/-! Projection of a sign condition. Only distinct roots of
the sample polynomial enter the sum. No genericity or finite-fiber
condition is required of the original question. -/
open Polynomial Filter Set Topology
noncomputable section
namespace SU8.SignTable
set_option maxHeartbeats 900000

variable {p q r : ℝ[X]} {x y : ℝ}

open scoped Classical
variable {D H : Type} {F : Domain D} {f g h : D → ℝ} {u v : D → Prop}
variable {a b c : D → ℝ[X]} {m n : ℕ}
variable {l k : (D × ℝ) → ℝ} {P Q : (D × ℝ) → Prop}

theorem Test.project (h : Test F.extend P) : Test F (fun d => ∃ x, P (d,x)) := by
  obtain ⟨a,b,e,w⟩ := h.samples
  apply (h.condition.indicator.sum b).positive.congr
  intro d
  constructor
  · intro g
    by_contra! t
    simp [bit,t] at g
  intro t
  obtain ⟨x,u,v⟩ := w d t
  apply Finset.sum_pos'
  · intro y _;unfold bit;split <;> norm_num
  exact ⟨x,Multiset.mem_toFinset.mpr ((mem_roots (e d)).mpr u),by simp [bit,v]⟩

theorem Test.forallReal (h : Test F.extend P) : Test F (fun d => ∀ x, P (d,x)) :=
  h.not.project.not.congr fun _ => by simp

def Change (F : Domain D) (G : Domain H) (e : D → H) :=
  ∀ ⦃f⦄, Reg G f → Reg F (fun d => f (e d))

variable {G : Domain H} {e : D → H}
theorem Change.test (t : Change F G e) {p : H → Prop} (h : Test G p) :
    Test F (fun d => p (e d)) := t h.asReal

theorem Change.form (t : Change F G e) {a : H → ℝ[X]} (h : Form G a) :
    Form F (fun d => a (e d)) := by
  obtain ⟨n,v⟩ := h.bound
  exact ⟨⟨n,fun d => v (e d)⟩,fun j => t (h.coeff j)⟩

theorem Change.signs (t : Change F G e) (b : Reg F f) {g : H × ℝ → ℝ} (h : Signs G g) :
    Reg F (fun d => g (e d,f d)) := by
  induction h with
  | basic a => exact ((t.form a).evaluate b).sign
  | scale a _ l => exact (t a).mul l
  | add _ _ l k => exact l.add k

theorem Change.pair (t : Change F G e) (b : Reg F f) :
    Change F G.extend (fun d => (e d,f d)) := by
  intro g h
  change Piece G g at h
  induction h with
  | fraction a c => exact ((t.form a).evaluate b).div ((t.form c).evaluate b)
  | @choose p _ _ i h _ _ x y =>
    letI : ∀ d, Decidable (p (e d,f d)) := fun d => i (e d,f d)
    exact Reg.branch (u:=fun d => p (e d,f d)) (t.signs b h.indicator) x y

theorem Change.refl (F : Domain D) : Change F F id := fun _ h => h
theorem Change.fst (F : Domain D) : Change F.extend F Prod.fst := fun _ h => h.pull
theorem Change.then_change {J : Type} {K : Domain J} {z : H → J}
    (t : Change F G e) (b : Change G K z) : Change F K (fun d => z (e d)) := fun _ h => t (b h)

theorem Test.specialize (h : Test F.extend P) (b : Reg F f) :
    Test F (fun d => P (d,f d)) := ((Change.refl F).pair b).test h

end SU8.SignTable
