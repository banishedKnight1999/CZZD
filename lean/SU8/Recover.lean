import SU8.Finite
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation SU8.Polar
open SU8.Physical SU8.Plane SU8.ParamLine SU8.ChartRaw SU8.Elimination SU8.Finite
noncomputable section
namespace SU8.Recover
variable {U : M8} {E : Triple}
theorem hermitian (U : M8) (p : Axes) : (H U p)ᴴ = H U p := by
  have hs : (invol U p)ᴴ = invol U p := by
    rw [← obs_rotated,obs,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp [Z,diag2,fromBlocks_conjTranspose,Matrix.mul_assoc]
  rw [blocks,fromBlocks_conjTranspose,fromBlocks_inj] at hs
  exact hs.1

theorem trace_zero {A : M4} (hh : Aᴴ = A) (ht : A.trace.re = 0) : A.trace = 0 := by
  have he := trace_conjTranspose A
  rw [hh,Complex.star_def] at he
  apply Complex.ext ht
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  rw [Complex.zero_im];linarith

theorem balanced_input (hu : Un U) (hd : transversal U) (D : Forms U E)
    (hv : vertical D ≠ 0) {t : ℝ} {z : Option ℝ} (hz : z ∈ inputs D t) :
    ∃ (x : S2) (a : ℝ), 0 < a ∧ Balanced U (x,y t) ∧
      SU8.Finite.cross U t z = (a:ℂ) • K U (x,y t) := by
  obtain ⟨x,c,hc,hx,ht⟩ := unit_direction hd t z
  change dir U t z = c • x.val at hx
  have hb : b U t z = 0 := by
    rw [D.ef]
    exact (mem_projective (regularSlice D.df (by decide) hv t) z).mp hz
  have hh := hermitian U (x,y t)
  have ha : 0 < c * (1+t^2) := by positivity
  refine ⟨x,c*(1+t^2),ha,⟨trace_zero hh ?_,trace_zero (by rw [conjTranspose_pow,hh]) ?_⟩,?_⟩
  · have hm := moment hu x.val t
    have he : top U t x.val = ((1+t^2:ℝ):ℂ) • H U (x,y t) := by
      simpa using top_scale U x t 1
    rw [he,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at hm
    exact (mul_eq_zero.mp (hm.trans ht)).resolve_left (by positivity)
  · rw [b,SU8.Finite.first,hx,top_scale,trace_cube_smul,← Complex.ofReal_pow,
      Complex.re_ofReal_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left (by positivity)
  · rw [SU8.Finite.cross,hx,low_scale]


/-- Every candidate passing the sign and positivity tests gives the
original target, with genuine input and output spinors. -/
theorem accepted (hu : Un U) (hd : transversal U) (D : Forms U E)
    (hv : vertical D ≠ 0) {t : ℝ} {z : Option ℝ}
    (hz : z ∈ inputs D t) (hp : Pass E (SU8.Finite.cross U t z)) :
    ∃ (x : S2) (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = (roll (half t))ᴴ * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame x)ᴴ ∧
      u.a+u.d = Real.pi/2 ∧ u.b+u.c = Real.pi/2 ∧
      B*Aᴴ = polar (SU8.Finite.cross U t z) ∧ F E (B*Aᴴ) = 0 := by
  obtain ⟨x,a,ha,hb,he⟩ := balanced_input hu hd D hv hz
  rw [he] at hp ⊢
  exact ⟨x,ParamLine.reconstruct_real hu E t x hb ha hp⟩

def solution (U : M8) (E : Triple) (t : ℝ) (z : Option ℝ) :=
  ∃ (x : S2) (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
    U = (roll (half t))ᴴ * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame x)ᴴ ∧
    u.a+u.d = Real.pi/2 ∧ u.b+u.c = Real.pi/2 ∧
    B*Aᴴ = polar (SU8.Finite.cross U t z) ∧ F E (B*Aᴴ) = 0

theorem finite_reconstruction (hu : Un U) (D : Forms U E)
    (hd : transversal U) (reg : Regular U) (hv : vertical D ≠ 0)
    (hn : (projection D).eval 0 ≠ 0) :
    (positiveRoots (projection D)).card ≤ 648 ∧ (∀ t, (inputs D t).card ≤ 3) ∧
    (∃ t ∈ positiveRoots (projection D), ∃ z ∈ inputs D t, Pass E (SU8.Finite.cross U t z)) ∧
    (∀ t, ∀ z ∈ inputs D t, Pass E (SU8.Finite.cross U t z) → solution U E t z) :=
  ⟨output_count hu hd D hn,input_count D hv,candidate hu hd reg D hv hn,
    fun _ _ hz hp => accepted hu hd D hv hz hp⟩

end SU8.Recover
