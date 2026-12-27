import SU8.RightRegular
import Mathlib.Analysis.Analytic.IsolatedZeros
/-!
An algebraic path followed by radial normalization suffices for the
existence statement. The raw minors on the path are polynomials, all
nonzero at the common witness (1+2i,1+3i,1+4i). Their zeros therefore
miss a punctured neighbourhood of zero. No claim about the mesh size
of the separate finite-precision algorithm is used.
-/
open Filter Topology Matrix SU8.Word SU8.Cartan SU8.Junction SU8.Fiber SU8.RightLayers SU8.Selection
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.RightAlignment
set_option maxHeartbeats 1200000

def line (a b t : ℝ) := a+t*(b-a)
def arc (z : S1) (b t : ℝ) : ℂ := ⟨line z.val.re 1 t,line z.val.im b t⟩

def rad (x : ℂ) : S1 :=
  if h : x ≠ 0 then ⟨x / (‖x‖:ℂ), by
    rw [norm_div,Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]⟩
  else ⟨1,norm_one⟩

theorem arc_zero (z : S1) (b : ℝ) : arc z b 0 = z.val := by
  apply Complex.ext <;> simp [arc,line]

theorem arc_one (z : S1) (b : ℝ) : arc z b 1 = ⟨1,b⟩ := by
  apply Complex.ext <;> simp [arc,line]

theorem arc_nz (z : S1) (b : ℝ) : ∀ᶠ t in 𝓝[≠] (0:ℝ), arc z b t ≠ 0 := by
  have ha : Continuous (arc z b) := by
    have he : arc z b = fun t => (line z.val.re 1 t:ℂ) + (line z.val.im b t:ℂ)*Complex.I := by
      funext t;apply Complex.ext <;> simp [arc]
    rw [he];unfold line;fun_prop
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact ha.continuousAt.eventually_ne
    (by rw [arc_zero];exact norm_ne_zero_iff.mp (z.property.symm ▸ one_ne_zero))

theorem rad_arc (z : S1) (b : ℝ) :
    Tendsto (fun t => rad (arc z b t)) (𝓝[≠] (0:ℝ)) (𝓝 z) := by
  rw [tendsto_subtype_rng]
  have ha : Continuous (arc z b) := by
    have he : arc z b = fun t => (line z.val.re 1 t:ℂ) + (line z.val.im b t:ℂ)*Complex.I := by
      funext t;apply Complex.ext <;> simp [arc]
    rw [he];unfold line;fun_prop
  have ht : Tendsto (arc z b) (𝓝[≠] 0) (𝓝 z.val) :=
    arc_zero z b ▸ tendsto_nhdsWithin_of_tendsto_nhds (ha.tendsto 0)
  have hn : Tendsto (fun t => (‖arc z b t‖ : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [z.property] using (Complex.continuous_ofReal.tendsto _).comp ht.norm
  have h : Tendsto (fun t => arc z b t / (‖arc z b t‖:ℂ)) (𝓝[≠] 0) (𝓝 z.val) := by
    simpa using ht.div hn one_ne_zero
  apply h.congr'
  filter_upwards [arc_nz z b] with t h
  simp [rad,h]

def XX (x y z : ℂ) : Col :=
  ![x.re*y.re*z.re,-x.re*y.im*z.im,-y.re*z.im*x.im,-z.re*x.im*y.im]
def YY (x y z : ℂ) : Col :=
  ![x.im*y.im*z.im,-x.im*y.re*z.re,-y.im*z.re*x.re,-z.im*x.re*y.re]

theorem radial_minor {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (i j : Fin 4) (h : minor (XX x y z) (YY x y z) i j ≠ 0) :
    minor (xr (rad x) (rad y) (rad z)) (yi (rad x) (rad y) (rad z)) i j ≠ 0 := by
  let D := ‖x‖*‖y‖*‖z‖
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr hy)) (norm_ne_zero_iff.mpr hz)
  have hX (k : Fin 4) : xr (rad x) (rad y) (rad z) k = XX x y z k / D := by
    fin_cases k <;> simp [rad,hx,hy,hz,xr,XX,Complex.div_ofReal_re,Complex.div_ofReal_im,D] <;> ring
  have hY (k : Fin 4) : yi (rad x) (rad y) (rad z) k = YY x y z k / D := by
    fin_cases k <;> simp [rad,hx,hy,hz,yi,YY,Complex.div_ofReal_re,Complex.div_ofReal_im,D] <;> ring
  simp only [minor,hX,hY,div_mul_div_comm,← sub_div]
  exact div_ne_zero h (mul_ne_zero hD hD)

theorem isolated {f : ℝ → ℝ} (h : ∀ t, AnalyticAt ℝ f t) (he : f 1 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), f t ≠ 0 := by
  refine (h 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hh => ?_
  have hA : AnalyticOnNhd ℝ f Set.univ := fun x _ => h x
  exact he (congrFun (hA.eq_of_eventuallyEq analyticOnNhd_const (z₀:=0) hh) 1)

theorem line_analytic (a b t : ℝ) : AnalyticAt ℝ (line a b) t :=
  analyticAt_const.add (analyticAt_id.mul analyticAt_const)

theorem xx_analytic (x y z : S1) (i : Fin 4) (r : ℝ) :
    AnalyticAt ℝ (fun t => XX (arc x 2 t) (arc y 3 t) (arc z 4 t) i) r := by
  fin_cases i
  · exact ((line_analytic _ _ r).mul (line_analytic _ _ r)).mul (line_analytic _ _ r)
  all_goals exact ((line_analytic _ _ r).neg.mul (line_analytic _ _ r)).mul (line_analytic _ _ r)

theorem yy_analytic (x y z : S1) (i : Fin 4) (r : ℝ) :
    AnalyticAt ℝ (fun t => YY (arc x 2 t) (arc y 3 t) (arc z 4 t) i) r := by
  fin_cases i
  · exact ((line_analytic _ _ r).mul (line_analytic _ _ r)).mul (line_analytic _ _ r)
  all_goals exact ((line_analytic _ _ r).neg.mul (line_analytic _ _ r)).mul (line_analytic _ _ r)

theorem regular_arcs (x y z : S1) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i j, i ≠ j →
      minor (xr (rad (arc x 2 t)) (rad (arc y 3 t)) (rad (arc z 4 t)))
        (yi (rad (arc x 2 t)) (rad (arc y 3 t)) (rad (arc z 4 t))) i j ≠ 0 := by
  apply eventually_all.mpr;intro i
  apply eventually_all.mpr;intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hn => (hn hij).elim
  let f : ℝ → ℝ := fun t => minor (XX (arc x 2 t) (arc y 3 t) (arc z 4 t))
      (YY (arc x 2 t) (arc y 3 t) (arc z 4 t)) i j
  have ha (r : ℝ) : AnalyticAt ℝ f r :=
    ((xx_analytic x y z i r).mul (yy_analytic x y z j r)).sub
      ((yy_analytic x y z i r).mul (xx_analytic x y z j r))
  have he : f 1 ≠ 0 := by
    unfold f;rw [arc_one,arc_one,arc_one]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | norm_num [minor,XX,YY]
  filter_upwards [arc_nz x 2,arc_nz y 3,arc_nz z 4, isolated ha he] with t hx hy hz h
  exact fun _ => radial_minor hx hy hz i j h

end SU8.RightAlignment
