import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.Basic
/-! §2. X is the axis space. Y retains frames and relative matrices.
The product-of-spheres theorem and geometric data are hypotheses. -/
open Set Metric
noncomputable section
namespace SU8.Compatibility
variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]

def ZeroPrinciple (a b : X → X) : Prop :=
  ∀ h : X → ℂ, ∀ g : X → ℝ, Continuous h → Continuous g →
    (∀ x, h (a x) = -h x) → (∀ x, h (b x) = h x) →
    (∀ x, g (a x) = g x) → (∀ x, g (b x) = -g x) →
    ∃ x, h x = 0 ∧ g x = 0

def signSet (G : Set (X × Y)) (f : Y → ℝ) : Set X :=
  Prod.fst '' (G ∩ {p | 0 ≤ f p.2})

omit [MetricSpace X] [TopologicalSpace Y] in
theorem mem_signSet {G : Set (X × Y)} {f : Y → ℝ} {x : X} :
    x ∈ signSet G f ↔ ∃ y, (x,y) ∈ G ∧ 0 ≤ f y := by
  constructor
  · rintro ⟨⟨z,y⟩,⟨h,hf⟩,rfl⟩
    exact ⟨y,h,hf⟩
  · rintro ⟨y,h,hf⟩
    exact ⟨(x,y),⟨h,hf⟩,rfl⟩

theorem closed_signSet {G : Set (X × Y)} {f : Y → ℝ}
    (hc : IsCompact G) (hf : Continuous f) : IsClosed (signSet G f) :=
  ((hc.inter_right (isClosed_le continuous_const (hf.comp continuous_snd))).image
    continuous_fst).isClosed

omit [MetricSpace X] in
theorem fibre_zero {G : Set (X × Y)} {f : Y → ℝ} {x : X}
    (hc : IsPreconnected {y | (x,y) ∈ G}) (hf : Continuous f)
    (hp : x ∈ signSet G f) (hn : x ∈ signSet G (-f)) :
    ∃ y, (x,y) ∈ G ∧ f y = 0 := by
  obtain ⟨u, hu, hu'⟩ := mem_signSet.mp hp
  obtain ⟨v, hv, hv'⟩ := mem_signSet.mp hn
  have hv0 : f v ≤ 0 := neg_nonneg.mp hv'
  exact hc.intermediate_value (a := v) (b := u) hv hu hf.continuousOn ⟨hv0,hu'⟩

omit [MetricSpace X] in
theorem involutive_image {S T : Set X} {a : X → X}
    (hi : Function.Involutive a) (h : ∀ x ∈ S, a x ∈ T) (k : ∀ x ∈ T, a x ∈ S) :
    a '' S = T := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h y hy
  · intro hx
    exact ⟨a x,k x hx,hi x⟩

omit [MetricSpace X] [TopologicalSpace Y] in
theorem map_sign {G : Set (X × Y)} {f g : Y → ℝ} {a : X → X}
    (ha : ∀ x y, (x,y) ∈ G → ∃ v, (a x,v) ∈ G ∧ g v = f y) :
    ∀ x ∈ signSet G f, a x ∈ signSet G g := by
  intro x hx
  obtain ⟨y,hy,hy'⟩ := mem_signSet.mp hx
  obtain ⟨v,hv,hv'⟩ := ha x y hy
  exact mem_signSet.mpr ⟨v,hv,by rwa [hv']⟩

theorem transport {S T : Set X} {a : X → X}
    (i : Isometry a) (hi : Function.Involutive a) (h : ∀ x ∈ S, a x ∈ T)
    (k : ∀ x ∈ T, a x ∈ S) (x : X) :
    infDist (a x) T = infDist x S := by
  rw [← involutive_image hi h k, infDist_image i]

theorem compatible_axes
    {a b : X → X} (ia : Isometry a) (ib : Isometry b)
    (aa : Function.Involutive a) (bb : Function.Involutive b)
    (bu : ZeroPrinciple a b)
    (m z : X → ℂ) (cm : Continuous m) (cz : Continuous z) (nz : ∀ x, z x ≠ 0)
    (ma : ∀ x, m (a x) = -m x) (mb : ∀ x, m (b x) = -m x)
    (za : ∀ x, z (a x) = z x) (zb : ∀ x, z (b x) = -z x)
    (G : Set (X × Y)) (compact : IsCompact G)
    (surj : ∀ x, m x = 0 → ∃ y, (x,y) ∈ G)
    (conn : ∀ x, m x = 0 → IsPreconnected {y | (x,y) ∈ G})
    (f : Y → ℝ) (cf : Continuous f)
    (fa : ∀ x y, (x,y) ∈ G → ∃ v, (a x,v) ∈ G ∧ f v = f y)
    (fb : ∀ x y, (x,y) ∈ G → ∃ v, (b x,v) ∈ G ∧ f v = -f y) :
    ∃ x y, m x = 0 ∧ (x,y) ∈ G ∧ f y = 0 := by
  let h := fun x => z x * m x
  have ch : Continuous h := cz.mul cm
  have ha : ∀ x, h (a x) = -h x := by intro x; simp [h,ma,za]
  have hb : ∀ x, h (b x) = h x := by intro x; simp [h,mb,zb]
  have h0 : ∀ x, h x = 0 → m x = 0 :=
    fun x hx => (mul_eq_zero.mp hx).resolve_left (nz x)
  let P := signSet G f
  let N := signSet G (-f)
  have cp : IsClosed P := closed_signSet compact cf
  have cn : IsClosed N := closed_signSet compact cf.neg
  have ap : ∀ x ∈ P, a x ∈ P := map_sign fa
  have an : ∀ x ∈ N, a x ∈ N := by
    apply map_sign
    intro x y hy
    obtain ⟨v,hv,hv'⟩ := fa x y hy
    exact ⟨v,hv,by simp [hv']⟩
  have bp : ∀ x ∈ P, b x ∈ N := by
    apply map_sign
    intro x y hy
    obtain ⟨v,hv,hv'⟩ := fb x y hy
    exact ⟨v,hv,by simp [hv']⟩
  have bn : ∀ x ∈ N, b x ∈ P := map_sign fb
  have cover : ∀ x, m x = 0 → x ∈ P ∨ x ∈ N := by
    intro x hx
    obtain ⟨y,hy⟩ := surj x hx
    rcases le_total 0 (f y) with hpos | hneg
    · exact Or.inl (mem_signSet.mpr ⟨y,hy,hpos⟩)
    · exact Or.inr (mem_signSet.mpr ⟨y,hy,neg_nonneg.mpr hneg⟩)
  obtain ⟨w,hw,_⟩ := bu h (fun _ => 0) ch continuous_const ha hb
    (fun _ => rfl) (fun _ => neg_zero.symm)
  have both : P.Nonempty ∧ N.Nonempty := by
    rcases cover w (h0 w hw) with p | n
    · exact ⟨⟨w,p⟩,⟨b w,bp w p⟩⟩
    · exact ⟨⟨b w,bn w n⟩,⟨w,n⟩⟩
  let g := fun x => infDist x N - infDist x P
  have cg : Continuous g := (continuous_infDist_pt N).sub (continuous_infDist_pt P)
  have ga : ∀ x, g (a x) = g x := by
    intro x
    exact congrArg₂ (· - ·) (transport ia aa an an x) (transport ia aa ap ap x)
  have gb : ∀ x, g (b x) = -g x := by
    intro x
    simp only [g, transport ib bb bp bn x, transport ib bb bn bp x, neg_sub]
  obtain ⟨x,hx,gx⟩ := bu h g ch cg ha hb ga gb
  have mx := h0 x hx
  have eq : infDist x N = infDist x P := sub_eq_zero.mp gx
  have overlap : x ∈ P ∧ x ∈ N := by
    rcases cover x mx with p | n
    · exact ⟨p,(cn.mem_iff_infDist_zero both.2).mpr (eq.trans (infDist_zero_of_mem p))⟩
    · exact ⟨(cp.mem_iff_infDist_zero both.1).mpr (eq.symm.trans (infDist_zero_of_mem n)),n⟩
  obtain ⟨y,hy,fy⟩ := fibre_zero (conn x mx) cf overlap.1 overlap.2
  exact ⟨x,y,mx,hy,fy⟩

/-- Compact closure in §§9 and 10. -/
theorem coverage_from_approximation {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (word : K → X) (cw : Continuous word)
    (approx : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ u : K, dist x (word u) < ε) :
    Function.Surjective word := by
  intro x
  have closed : IsClosed (Set.range word) := (isCompact_range cw).isClosed
  change x ∈ Set.range word
  rw [← closed.closure_eq, Metric.mem_closure_iff]
  intro ε he
  obtain ⟨u,hu⟩ := approx x ε he
  exact ⟨word u,Set.mem_range_self u,hu⟩

end SU8.Compatibility
