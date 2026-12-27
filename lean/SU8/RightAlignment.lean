import SU8.RightDensity

/-! A global regularization lemma for §8. The neighborhood statement
is on actual two-qubit matrices in SU(4), including degenerate inputs. -/

open Filter Topology Matrix SU8.Word SU8.Cartan SU8.Junction SU8.Fiber SU8.RightLayers SU8.Selection
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightAlignment
set_option maxHeartbeats 1200000

def vary (s : Col) (t : ℝ) : Col := fun i => line (s i) 1 t

theorem vary_normal (s : Col) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), dot (normalize4 (vary s t)) (normalize4 (vary s t)) = 1 ∧
      ∀ i, normalize4 (vary s t) i ≠ 0 := by
  have h : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, vary s t i ≠ 0 := by
    apply eventually_all.mpr;intro i
    exact isolated (line_analytic (s i) 1) (by simp [vary,line])
  filter_upwards [h] with t ht
  have hn : vary s t ≠ 0 := fun e => ht 0 (congrFun e 0)
  obtain ⟨hd,he,_⟩ := normalize4_spec hn
  exact ⟨he,fun i => div_ne_zero (ht i) hd⟩

theorem vary_limit (s : Col) (hu : dot s s = 1) :
    Tendsto (fun t => normalize4 (vary s t)) (𝓝[≠] (0:ℝ)) (𝓝 s) := by
  have hs : Tendsto (vary s) (𝓝[≠] (0:ℝ)) (𝓝 s) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h : Tendsto (line (s i) 1) (𝓝[≠] (0:ℝ)) (𝓝 (line (s i) 1 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (line_analytic _ _ _).continuousAt
    rw [show line (s i) 1 0 = s i by simp [line]] at h
    exact h
  have hn : Continuous norm4 := by
    unfold norm4; simp only [dot,Fin.sum_univ_four]; fun_prop
  have he := (hn.tendsto s).comp hs
  rw [show norm4 s = 1 by simp [norm4,hu]] at he
  apply tendsto_pi_nhds.mpr;intro i
  have h := (tendsto_pi_nhds.mp hs i).div he one_ne_zero
  rw [div_one] at h
  exact h

attribute [local fun_prop] Complex.continuous_conj

theorem rowQ_continuous : Continuous rowQ := by
  apply continuous_matrix;intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rowQ,quatW,quat,spin,scalarRow,Complex.star_def] <;> fun_prop

theorem interaction_continuous (S : Single) : Continuous (interaction S) := by
  unfold interaction
  exact (Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp continuous_subtype_val)).smul continuous_const |>.add
    (((Complex.continuous_ofReal.comp
      (Complex.continuous_im.comp continuous_subtype_val)).mul continuous_const).smul continuous_const)

def whole (R L M : Single) (p : Col × S1 × S1 × S1) : Pair :=
  family p.1 R L M p.2.1 p.2.2.1 p.2.2.2

theorem whole_continuous (R L M : Single) : Continuous (whole R L M) := by
  have hl : Continuous (fun p : Col × S1 × S1 × S1 => (Rᴴ * rowQ p.1) ⊗ₖ L) := by
    apply continuous_matrix;intro i j
    simp only [kroneckerMap_apply]
    exact ((continuous_const.matrix_mul
      (rowQ_continuous.comp continuous_fst)).matrix_elem _ _).mul continuous_const
  exact (hl.matrix_mul ((((interaction_continuous pauliX).comp continuous_snd.fst).matrix_mul
    ((interaction_continuous pauliY).comp continuous_snd.snd.fst)).matrix_mul
    ((interaction_continuous pauliZ).comp continuous_snd.snd.snd))).matrix_mul continuous_const

theorem approximate (s : Col) (hu : dot s s = 1) {R L M : Single}
    (hR : R ∈ SU B) (hL : L ∈ SU B) (hM : M ∈ SU B) (x y z : S1) :
    family s R L M x y z ∈ closure {U : Pair | U ∈ SU P ∧ good U} := by
  have ht := (vary_limit s hu).prodMk_nhds
    ((rad_arc x 2).prodMk_nhds ((rad_arc y 3).prodMk_nhds (rad_arc z 4)))
  apply mem_closure_of_tendsto (((whole_continuous R L M).tendsto _).comp ht)
  filter_upwards [vary_normal s,regular_arcs x y z] with t h d
  exact ⟨family_su hR hL hM h.1 _ _ _,regular hR hL hM h.1 h.2 _ _ _ d⟩

/-- Proposition 8.1, qualitative version. No Cartan simplicity,
invertibility of a cofactor matrix, or spectral gap is assumed. -/
theorem global (H : Pair) (h : H ∈ SU P) :
    H ∈ closure {U : Pair | U ∈ SU P ∧ good U} := by
  obtain ⟨A,L,R,M,x,y,z,hA,hL,hR,hM,rfl⟩ := signed_cartan H h
  obtain ⟨t,ht,he⟩ := quatW_exists ((SU B).mul_mem hR hA)
  have hu : dot (scalarRow t) (scalarRow t) = 1 := by
    simpa [dot,unitVec,scalarRow,Fin.sum_univ_four] using ht
  have hh := approximate _ hu hR hL hM x y z
  rw [family,rowQ_inv,← he,← Matrix.mul_assoc Rᴴ,show Rᴴ * R = 1 from uu hR,Matrix.one_mul] at hh
  exact hh

/-- A Frobenius-neighborhood version of the result. -/
theorem within {H : Pair} (h : H ∈ SU P) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Pair, U ∈ SU P ∧ good U ∧ (∑ i, ∑ j, ‖H i j - U i j‖^2) < ε^2 := by
  let f (U : Pair) := ∑ i, ∑ j, ‖H i j - U i j‖^2
  have hf : Continuous f := by
    apply continuous_finset_sum;intro i _
    apply continuous_finset_sum;intro j _
    exact (continuous_const.sub (continuous_id.matrix_elem i j)).norm.pow 2
  have hs : IsOpen {U : Pair | f U < ε^2} := isOpen_lt hf continuous_const
  obtain ⟨U,hg,hu⟩ := mem_closure_iff.mp (global H h) _ hs
    (show f H < ε^2 by simpa [f] using sq_pos_of_pos he)
  exact ⟨U,hu.1,hu.2,hg⟩

end SU8.RightAlignment
