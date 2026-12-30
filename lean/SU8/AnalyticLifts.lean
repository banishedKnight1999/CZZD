import SU8.SimpleFactor

/-! A common choice of three analytic branches supplies both exceptional lifts. The
vanishing scalar factors are simple in z. -/
open Filter Topology SU8.BranchSeries
noncomputable section
namespace SU8.Holomorphic
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {x y w : S} {f g u : ℂ → ℂ} {a z : ℂ} {n : ℕ}

open Polynomial SU8.BranchFiber SU8.BranchResultant SU8.Exceptional

variable {d : Data} {r : Paths}

structure AtJoin (d : Data) (z : ℂ) (r : Paths) : Prop extends Three d.b z r where
  one : ∃! j, member d z r j 0 = 0
  transverse : ∀ j, member d z r j 0 = 0 → deriv (member d z r j) 0 ≠ 0
  all : ∀ i, ∃ x, BranchAt d z t x (fun v => v) (r i)

theorem join (h : d.Good) (hz : eval z (d.Q*d.E) = 0) : ∃ r, AtJoin d z r := by
  obtain ⟨hl,hj,hn,hw⟩ := h.off z hz
  obtain ⟨r,k⟩ := three h.cubic hl hj
  refine ⟨r,k,single h k hz,?_,?_⟩
  · rintro ⟨_|_,i⟩ hi
    · exact k.contact h.degreeD hj h.simple.of_mul_right (i := i) (by simpa [member,component] using hi)
    · exact k.contact h.degreeQ hj h.simple.of_mul_left (i := i) (by simpa [member,component] using hi)
  · intro i
    obtain ⟨x,hx⟩ := expansion (k.analytic i)
    have e : curve d.b z t x = 0 := (variable_t.curve hx z d.b).unique zero_expansion (k.apply i)
    have h₀ : at0 t = 0 := PowerSeries.constantCoeff_X
    refine ⟨x,⟨h₀,e,?_,hw⟩,variable_t,hx,k.apply i⟩
    rw [BranchFiber.start _ _ h₀,hx.start]
    exact avoid h.cubic h.degreeN hn (k.center.2 i)

theorem AtJoin.atQ (h : d.Good) (k : AtJoin d z r) (hz : eval z d.Q = 0) :
    ∃ i w x J, Ramification d z w x (r i) J := by
  obtain ⟨i,hi,_⟩ := k.toThree.single h.degreeQ h.simple.of_mul_left hz
  obtain ⟨y,L⟩ := k.all i
  have he := (exclusive h z).resolve_left (not_not.mpr hz)
  have hq : at0 (curve d.q z t y) = 0 := by
    rw [BranchFiber.start _ _ L.1.centre,L.2.2.1.start,hi]
  have hd : at0 (curve d.d z t y) ≠ 0 := by
    rw [BranchFiber.start _ _ L.1.centre,L.2.2.1.start]
    exact k.toThree.absent h.degreeD he i
  exact ⟨i,ramified_from h hz _ L hq hd
    (k.transverse (true,i) (by simpa [member,component] using hi))⟩

structure Regular (d : Data) (z : ℂ) (x : S) (g : ℂ → ℂ) : Prop where
  path : BranchAt d z t x (fun v => v) g
  repeated : at0 (curve d.d z t x) = 0
  nonzero : at0 (curve d.q z t x) ≠ 0
  roots : ∀ ρ : S, ρ^2 = curve d.q z t x →
    ∃ f, Expansion ρ f ∧ AnalyticAt ℂ f 0 ∧ f 0 = at0 ρ ∧
      (∀ᶠ v in 𝓝 0, f v ^ 2 = qValue d z g v)

theorem AtJoin.atE (h : d.Good) (k : AtJoin d z r) (hz : eval z d.E = 0) :
    ∃ i x, Regular d z x (r i) := by
  obtain ⟨i,hi,_⟩ := k.toThree.single h.degreeD h.simple.of_mul_right hz
  obtain ⟨x,L⟩ := k.all i
  have hq := (exclusive h z).resolve_right (not_not.mpr hz)
  have hd : at0 (curve d.d z t x) = 0 := by
    rw [BranchFiber.start _ _ L.1.centre,L.2.2.1.start,hi]
  have hn : at0 (curve d.q z t x) ≠ 0 := by
    rw [BranchFiber.start _ _ L.1.centre,L.2.2.1.start]
    exact k.toThree.absent h.degreeQ hq i
  exact ⟨i,x,L,hd,hn,fun _ e => (variable_t.curve L.2.2.1 z d.q).unit_root hn e⟩

end SU8.Holomorphic
