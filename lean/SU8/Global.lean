import SU8.Selection
import SU8.FiberPath
/-! Assembly at the level of the rotated CSD. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Compatibility
open scoped ComplexConjugate
noncomputable section
namespace SU8.Global
abbrev M8 := Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ

theorem rotate_phase {H K J R : M4} (r : Rel H K J R) {z : ℂ} (hz : ‖z‖ = 1) :
    Rel H (z • K) J (z • R) := by
  have hc : star z * z = 1 := by
    change conj z * z = 1
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  refine ⟨?_,?_,?_⟩
  · unfold Un
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
    exact r.1
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
    exact r.2.1
  · rw [Matrix.mul_smul, Matrix.smul_mul, r.2.2, smul_neg]

theorem reverse_in {H K J R : M4} (r : Rel H K J R) :
    Rel (-H) (-K) (-J) (-R) := by
  refine ⟨?_,?_,?_⟩
  · unfold Un
    rw [conjTranspose_neg, neg_mul_neg]
    exact r.1
  · rw [conjTranspose_neg,neg_mul_neg]
    exact r.2.1
  · rw [neg_mul_neg,neg_mul_neg,r.2.2]

theorem reverse_out {H K J R : M4} (r : Rel H K J R) :
    Rel J (-Kᴴ) H (-Rᴴ) := by
  refine ⟨?_,?_,?_⟩
  · unfold Un
    rw [conjTranspose_neg,neg_mul_neg]
    exact r.1.adj
  · rw [conjTranspose_neg,neg_mul_neg,conjTranspose_conjTranspose]
    have hu := r.1.right
    have h : R*Kᴴ = R*(Rᴴ*K)*Rᴴ := by
      conv_rhs => rw [← r.2.1.hermitian,conjTranspose_mul,conjTranspose_conjTranspose,
        Matrix.mul_assoc, Matrix.mul_assoc,hu,Matrix.mul_one]
    obtain ⟨B,hb⟩ := r.2.1
    refine ⟨B * Rᴴ, ?_⟩
    rw [h,hb,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  · have h := congrArg (fun M => Rᴴ*M*Rᴴ) r.2.2
    dsimp at h
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (Rᴴ*J), r.1.right,
        Matrix.mul_one, mul_neg, ← Matrix.mul_assoc, show Rᴴ*R = 1 from r.1,
        Matrix.one_mul, neg_mul] at h
    rw [mul_neg,neg_mul,neg_neg,h]

def Ang (u : Angles) : Fin 4 → ℝ := ![u.a,u.b,u.c,u.d]

structure Data where
  U : Axes → M8
  θ : Axes → Angles
  H : Axes → M4
  K : Axes → M4
  J : Axes → M4
  A : Axes → M4
  B : Axes → M4
  P : Axes → M4
  Q : Axes → M4
  C : Axes → M4
  S : Axes → M4
  cos_diag : ∀ p, C p = diagonal (fun i => (Real.cos (Ang (θ p) i) : ℂ))
  sin_diag : ∀ p, S p = diagonal (fun i => (Real.sin (Ang (θ p) i) : ℂ))
  au : ∀ p, Un (A p)
  bu : ∀ p, Un (B p)
  pu : ∀ p, Un (P p)
  qu : ∀ p, Un (Q p)
  fact : ∀ p, U p = diag2 (A p) (B p) * core (C p) (S p) * diag2 (P p) (Q p)
  blocks : ∀ p, obs (U p) = fromBlocks (H p) (K p)ᴴ (K p) (J p)
  cm : Continuous (fun p => moments (θ p))
  mx : ∀ p, moments (θ (revX p)) = -moments (θ p)
  my : ∀ p, moments (θ (revY p)) = -moments (θ p)
  inRev : ∀ p, H (revX p) = -H p ∧ J (revX p) = -J p ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ K (revX p) = z • (-K p)
  outRev : ∀ p, H (revY p) = J p ∧ J (revY p) = H p ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ K (revY p) = z • (-(K p)ᴴ)

theorem Data.csd (d : Data) (p : Axes) : CS (d.C p) (d.S p) := by
  rw [d.cos_diag p,d.sin_diag p]
  have bnd (i : Fin 4) : 0 ≤ Ang (d.θ p) i ∧ Ang (d.θ p) i ≤ Real.pi/2 := by
    let u := d.θ p
    change 0 ≤ Ang u i ∧ Ang u i ≤ Real.pi/2
    fin_cases i <;> simp [Ang] <;> constructor <;> linarith [u.h0,u.h1,u.h2,u.h3,u.h4]
  apply cs_diagonal (fun i => Real.cos (Ang (d.θ p) i)) (fun i => Real.sin (Ang (d.θ p) i))
  · intro i
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(bnd i).1,Real.pi_pos],(bnd i).2⟩
  · intro i
    exact Real.sin_nonneg_of_mem_Icc ⟨(bnd i).1, by linarith [(bnd i).2,Real.pi_pos]⟩
  · intro i
    exact Real.cos_sq_add_sin_sq _

def values (d : Data) (E : Triple) : Set (Axes × ℝ) :=
  {q | ∃ R, Rel (d.H q.1) (d.K q.1) (d.J q.1) R ∧ F E R = q.2}

theorem values_connected (d : Data) (E : Triple) (p : Axes) :
    IsPreconnected {t : ℝ | (p,t) ∈ values d E} := by
  have ht := csd_fiber_topology (d.csd p) (d.au p) (d.bu p) (d.pu p) (d.qu p)
    (d.fact p) (d.blocks p)
  have hf : Continuous (F E) := F_continuous E id (by
    intro i j
    exact (continuous_apply j).comp (continuous_apply i))
  exact ht.2.isConnected.isPreconnected.image (F E) hf.continuousOn

theorem value_flip_in (d : Data) (E : Triple) (p : Axes) (t : ℝ)
    (h : (p,t) ∈ values d E) : (revX p,t) ∈ values d E := by
  obtain ⟨R,r,rfl⟩ := (show ∃ R, Rel (d.H p) (d.K p) (d.J p) R ∧ F E R = t from h)
  obtain ⟨hh,hj,z,hz,hk⟩ := d.inRev p
  refine ⟨z • (-R),?_,(F_reversals E R z hz).1⟩
  simp only [hh,hj,hk]
  exact rotate_phase (reverse_in r) hz

theorem value_flip_out (d : Data) (E : Triple) (p : Axes) (t : ℝ)
    (h : (p,t) ∈ values d E) : (revY p,-t) ∈ values d E := by
  obtain ⟨R,r,rfl⟩ := (show ∃ R, Rel (d.H p) (d.K p) (d.J p) R ∧ F E R = t from h)
  obtain ⟨hh,hj,z,hz,hk⟩ := d.outRev p
  refine ⟨z • (-Rᴴ),?_,(F_reversals E R z hz).2⟩
  simp only [hh,hj,hk]
  exact rotate_phase (reverse_out r) hz

/-- The compact parameter may retain frames and an arbitrary reference CSD.
No section of this parameter space over the axes is asked for. -/
structure FrameCover (Z : Type*) [TopologicalSpace Z] (d : Data) where
  axes : Z → Axes
  onto : Function.Surjective axes
  ct : Continuous axes
  H : Z → M4
  K : Z → M4
  J : Z → M4
  V : Z → M4
  hH : Continuous H
  hK : Continuous K
  hJ : Continuous J
  hV : Continuous V
  ref : ∀ t, Rel (H t) (K t) (J t) (V t)
  liftH : ∀ t, H t = d.H (axes t)
  liftJ : ∀ t, J t = d.J (axes t)
  liftK : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ K t = z • d.K (axes t)

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {d : Data}

def graph (L : FrameCover Z d) : Set (Z × M4) :=
  {q | Rel (L.H q.1) (L.K q.1) (L.J q.1) q.2}

theorem graph_compact (L : FrameCover Z d) : IsCompact (graph L) := by
  have hset : graph L = {q : Z × M4 | q.2ᴴ*q.2 = 1 ∧
      q.2ᴴ * L.K q.1 = (L.V q.1)ᴴ * L.K q.1 ∧ L.J q.1 * q.2 = -(q.2 * L.H q.1)} := by
    ext q
    change Rel _ _ _ _ ↔ _
    constructor
    · intro hr
      exact ⟨hr.1,polar_unique hr (L.ref q.1),hr.2.2⟩
    · rintro ⟨hu,hk,hj⟩
      exact ⟨hu, by rw [hk]; exact (L.ref q.1).2.1, hj⟩
  have closed : IsClosed (graph L) := by
    rw [hset]
    exact (isClosed_eq (continuous_snd.matrix_conjTranspose.matrix_mul continuous_snd)
      continuous_const).inter ((isClosed_eq
      (continuous_snd.matrix_conjTranspose.matrix_mul (L.hK.comp continuous_fst))
      ((L.hV.comp continuous_fst).matrix_conjTranspose.matrix_mul (L.hK.comp continuous_fst))).inter
      (isClosed_eq ((L.hJ.comp continuous_fst).matrix_mul continuous_snd)
        (continuous_snd.matrix_mul (L.hH.comp continuous_fst)).neg))
  let row := (Set.univ : Set (Fin 4)).pi fun _ => Metric.closedBall (0:ℂ) 1
  let rect : Set M4 := Set.univ.pi fun _ => row
  have hc : IsCompact row := isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) 1)
  have hd : IsCompact rect := isCompact_univ_pi (fun _ => hc)
  apply (isCompact_univ.prod hd).of_isClosed_subset closed
  intro q hq
  refine ⟨Set.mem_univ _, ?_⟩
  intro i _ j _
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact entry_bound hq.1 i j)

theorem values_compact (L : FrameCover Z d) (E : Triple) : IsCompact (values d E) := by
  let proj := fun q : Z × M4 => (L.axes q.1, F E q.2)
  have cf : Continuous (F E) := F_continuous E id (by
    intro i j
    exact (continuous_apply j).comp (continuous_apply i))
  have cp : Continuous proj := (L.ct.comp continuous_fst).prodMk (cf.comp continuous_snd)
  have hset : proj '' graph L = values d E := by
    ext q
    constructor
    · rintro ⟨⟨t,R⟩,h,rfl⟩
      change Rel (L.H t) (L.K t) (L.J t) R at h
      obtain ⟨z,hz,hk⟩ := L.liftK t
      rw [L.liftH t, L.liftJ t, hk] at h
      have hzc : ‖conj z‖ = 1 := by simp [hz]
      have hz1 : conj z * z = 1 := by
        rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
        norm_num
      have hr := rotate_phase h hzc
      rw [smul_smul,hz1,one_smul] at hr
      exact ⟨_,hr,F_unit E R _ hzc⟩
    · rcases q with ⟨p,t⟩
      rintro ⟨R,hr,ht⟩
      obtain ⟨x,rfl⟩ := L.onto p
      obtain ⟨z,hz,hk⟩ := L.liftK x
      refine ⟨(x,z • R),?_,?_⟩
      · change Rel (L.H x) (L.K x) (L.J x) (z • R)
        rw [L.liftH x,L.liftJ x,hk]
        exact rotate_phase hr hz
      · exact Prod.ext rfl ((F_unit E R z hz).trans ht)
  rw [← hset]
  exact (graph_compact L).image cp

/-- Choice of bases under the trace conditions. The resulting relative matrix is
witnessed by an actual re-factorization of the rotated 8 × 8 matrix. -/
theorem compatible_csd (bu : ZeroPrinciple revX revY)
    (L : FrameCover Z d) (E : Triple) :
    ∃ p B' P' Q', Un B' ∧ Un P' ∧ Un Q' ∧
      d.U p = diag2 (d.A p) B' * core (d.C p) (d.S p) * diag2 P' Q' ∧
      (d.θ p).a + (d.θ p).d = Real.pi/2 ∧ (d.θ p).b + (d.θ p).c = Real.pi/2 ∧
      F E (B' * (d.A p)ᴴ) = 0 := by
  have nz (p : Axes) : p.2.val ≠ 0 := by
    intro h
    have h1 := p.2.property
    simp [h] at h1
  have hev : ∀ p, moments (d.θ p) = 0 → ∃ t, (p,t) ∈ values d E := by
    intro p _
    have hr := from_csd (d.csd p) (d.au p) (d.bu p) (d.pu p) (d.qu p)
      (d.fact p) (d.blocks p)
    exact ⟨_,_,hr,rfl⟩
  obtain ⟨p,t,hm,ht,h0⟩ := compatible_axes isoX isoY flipX flipY bu
    (fun p => moments (d.θ p)) (fun p => p.2.val) d.cm
    (continuous_subtype_val.comp continuous_snd) nz d.mx d.my (fun _ => rfl) (fun _ => rfl)
    (values d E) (values_compact L E) hev (fun p _ => values_connected d E p)
    id continuous_id (fun p t h => ⟨t,value_flip_in d E p t h,rfl⟩)
      (fun p t h => ⟨-t,value_flip_out d E p t h,rfl⟩)
  obtain ⟨R,hr,hR⟩ := ht
  obtain ⟨B',P',Q',hb,hp,hq,hu,he⟩ :=
    (relative_fiber_iff (d.csd p) (d.au p) (d.bu p) (d.pu p) (d.qu p)
      (d.fact p) (d.blocks p)).mp hr
  have hθ := (balanced _).mp hm
  exact ⟨p,B',P',Q',hb,hp,hq,hu,hθ.1,hθ.2,by rw [← he]; exact hR.trans h0⟩

end SU8.Global
