import SU8.Global
import SU8.Word
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! # Rotation data and the compact cover for the sign argument
The input spinor may jump at a pole. Only its action on the Pauli Z observable
is used to take limits. We work projectively with the output frame on the XZ
circle, so the off-diagonal compression is globally continuous too. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Compatibility SU8.Global
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.Rotation

def localGate (a b c d : ℂ) : M8 :=
  fromBlocks (a • (1:M4)) (b • (1:M4)) (c • (1:M4)) (d • (1:M4))

theorem local_mul (a b c d e f g h : ℂ) :
    localGate a b c d * localGate e f g h =
    localGate (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  simp only [localGate,fromBlocks_multiply, Matrix.smul_mul, Matrix.one_mul, smul_smul, add_smul]

theorem local_adj (a b c d : ℂ) :
    (localGate a b c d)ᴴ = localGate (conj a) (conj c) (conj b) (conj d) := by
  simp only [localGate,fromBlocks_conjTranspose,conjTranspose_smul,conjTranspose_one,Complex.star_def]

theorem local_Z : (Z : M8) = localGate 1 0 0 (-1) := by
  simp [Z,diag2,localGate]

theorem local_one : (1 : M8) = localGate 1 0 0 1 := by
  simp [localGate,fromBlocks_one]

theorem local_neg (a b c d : ℂ) :
    -(localGate a b c d) = localGate (-a) (-b) (-c) (-d) := by
  simp [localGate,fromBlocks_neg]

theorem local_congr {a b c d e f g h : ℂ} (ha : a=e) (hb : b=f) (hc : c=g) (hd : d=h) :
    localGate a b c d = localGate e f g h := by rw [ha,hb,hc,hd]

def spin (a b : ℂ) := localGate a (-(conj b)) b (conj a)

theorem spin_unit (a b : ℂ) (h : a * conj a + b * conj b = 1) : Un (spin a b) := by
  rw [Un,spin,local_adj,local_mul,local_one]
  simp only [map_neg, starRingEnd_self_apply]
  apply local_congr <;> first | ring1 | linear_combination h

theorem spin_axis (a b : ℂ) :
    obs (spin a b) =
      localGate (a*conj a-b*conj b) (2*a*conj b) (2*b*conj a) (-(a*conj a-b*conj b)) := by
  rw [obs,spin,local_Z,local_mul,local_adj,local_mul]
  simp only [map_neg, starRingEnd_self_apply]
  apply local_congr <;> ring

def transverse (x : S2) : ℂ := (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I
def bloch (x : S2) : M8 :=
  localGate (x.val 2 : ℂ) (conj (transverse x)) (transverse x) (-(x.val 2 : ℂ))

theorem transverse_norm (x : S2) :
    transverse x * conj (transverse x) = 1 - (x.val 2 : ℂ)^2 := by
  have h := x.property
  simp [Fin.sum_univ_succ] at h
  rw [Complex.mul_conj,transverse,Complex.normSq_apply]
  norm_num
  exact_mod_cast (show x.val 0 * x.val 0 + x.val 1*x.val 1 = 1 - x.val 2 ^ 2 by linarith)


theorem spin_of_data (x : S2) (a b : ℂ)
    (h : a * conj a + b * conj b = 1)
    (hz : a * conj a - b * conj b = (x.val 2:ℂ))
    (hw : 2 * b * conj a = transverse x) :
    Un (spin a b) ∧ obs (spin a b) = bloch x := by
  refine ⟨spin_unit _ _ h, ?_⟩
  rw [spin_axis,bloch,hz,hw]
  apply local_congr rfl _ rfl rfl
  rw [← hw]
  simp only [map_mul,map_ofNat,starRingEnd_self_apply]
  ring

theorem spin_exists (x : S2) : ∃ a b : ℂ, Un (spin a b) ∧ obs (spin a b) = bloch x := by
  have h := x.property
  simp [Fin.sum_univ_succ] at h
  have hl : -1 ≤ x.val 2 := by nlinarith [sq_nonneg (x.val 0),sq_nonneg (x.val 1)]
  rcases eq_or_lt_of_le hl with he|hp
  · refine ⟨0,1,spin_of_data x _ _ (by simp) (by simp [← he]) ?_⟩
    have h₀ : x.val 0 = 0 := by rw [← he] at h; nlinarith [sq_nonneg (x.val 1)]
    have h₁ : x.val 1 = 0 := by rw [← he] at h; nlinarith [sq_nonneg (x.val 0)]
    simp [transverse,h₀,h₁]
  · let t := Real.sqrt ((1+x.val 2)/2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have ht' : t^2 = (1+x.val 2)/2 := Real.sq_sqrt (by linarith)
    let a := (t:ℂ)
    let b := transverse x / (2*a)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have haq : a * conj a = (1+(x.val 2:ℂ))/2 := by
      simp only [a,Complex.conj_ofReal]
      exact_mod_cast (show t*t=(1+x.val 2)/2 by linarith)
    have hbq : b * conj b = (1-(x.val 2:ℂ))/2 := by
      unfold b
      rw [map_div₀,map_mul,map_ofNat,div_mul_div_comm,transverse_norm]
      rw [show (2*a)*(2*conj a) = 4*(a*conj a) by ring,haq]
      have hx : (1:ℂ)+x.val 2 ≠ 0 := by exact_mod_cast (show 1+x.val 2 ≠ 0 by linarith)
      field_simp
      ring
    refine ⟨a,b,spin_of_data x a b ?_ ?_ ?_⟩
    · rw [haq,hbq];ring
    · rw [haq,hbq];ring
    · have hca : conj a = a := Complex.conj_ofReal _
      rw [hca]
      unfold b
      field_simp; ring

def inFrame (x : S2) : M8 :=
  spin (spin_exists x).choose (spin_exists x).choose_spec.choose

theorem input_ok (x : S2) : Un (inFrame x) ∧ obs (inFrame x) = bloch x :=
  (spin_exists x).choose_spec.choose_spec

def cY (z : ℂ) : ℂ := (1+z)/2
def sY (z : ℂ) : ℂ := (1-z)*Complex.I/2
def outFrame (z : ℂ) : M8 := localGate (cY z) (sY z) (-(sY z)) (cY z)

theorem output_unit (y : S1) : Un (outFrame y.val) := by
  have hz : y.val * conj y.val = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,y.property];norm_num
  have hI := Complex.I_sq
  rw [Un,outFrame,local_adj,local_mul,local_one]
  simp only [cY,sY,map_div₀,map_mul,map_sub,map_add,map_neg,map_one,map_ofNat,Complex.conj_I]
  apply local_congr
  · linear_combination (1/2:ℂ) * hz - (1-y.val)*(1-conj y.val)/4 * hI
  · linear_combination -Complex.I/2 * hz
  · linear_combination Complex.I/2 * hz
  · linear_combination (1/2:ℂ) * hz - (1-y.val)*(1-conj y.val)/4 * hI

theorem out_axis (y : S1) : obs (outFrame y.val)ᴴ =
    localGate y.val.re y.val.im y.val.im (-(y.val.re:ℂ)) := by
  have hI := Complex.I_sq
  have hre : (y.val.re:ℂ) = (y.val+conj y.val)/2 := by
    apply Complex.ext <;> simp
  have him : (y.val.im:ℂ) = (conj y.val-y.val)*Complex.I/2 := by
    apply Complex.ext <;> simp
  rw [obs,conjTranspose_conjTranspose,outFrame,local_Z,local_adj,local_mul,local_mul,hre,him]
  simp only [cY,sY,map_div₀,map_mul,map_sub,map_add,map_neg,map_one,map_ofNat,Complex.conj_I]
  apply local_congr
  · linear_combination (1-y.val)*(1-conj y.val)/4 * hI
  · ring
  · ring
  · linear_combination -(1-y.val)*(1-conj y.val)/4 * hI

def switch : M8 := fromBlocks (0:M4) 1 (-1) 0

theorem out_flip (y : ℂ) :
    outFrame (-y) = Complex.I • (switch * outFrame y) := by
  have hs : cY (-y) = -(Complex.I * sY y) := by
    unfold cY sY
    linear_combination (1-y)/2 * Complex.I_sq
  have hc : sY (-y) = Complex.I * cY y := by unfold sY cY; ring
  simp [outFrame, switch, localGate, fromBlocks_multiply, fromBlocks_smul, smul_smul,hs,hc]

def rotated (U : M8) (p : Axes) : M8 := outFrame p.2.val * U * inFrame p.1
def invol (U : M8) (p : Axes) : M8 :=
  (outFrame p.2.val * U) * bloch p.1 * (outFrame p.2.val * U)ᴴ

theorem rotated_unit {U : M8} (h : Un U) (p : Axes) : Un (rotated U p) :=
  ((output_unit p.2).mul h).mul (input_ok p.1).1

theorem obs_rotated (U : M8) (p : Axes) : obs (rotated U p) = invol U p := by
  rw [rotated,invol,← (input_ok p.1).2]
  simp only [obs,conjTranspose_mul,Matrix.mul_assoc]

def H (U : M8) (p : Axes) : M4 := (invol U p).toBlocks₁₁
def K (U : M8) (p : Axes) : M4 := (invol U p).toBlocks₂₁
def J (U : M8) (p : Axes) : M4 := (invol U p).toBlocks₂₂

theorem blocks (U : M8) (p : Axes) :
    invol U p = fromBlocks (H U p) (K U p)ᴴ (K U p) (J U p) := by
  have hs : (invol U p)ᴴ = invol U p := by
    rw [← obs_rotated,obs,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul]
    simp [Z,diag2,fromBlocks_conjTranspose,Matrix.mul_assoc]
  have hk : (invol U p).toBlocks₁₂ = (K U p)ᴴ := by
    ext i j
    exact (congrArg (fun M => M (Sum.inl i) (Sum.inr j)) hs.symm)
  simpa only [hk,H,K,J] using (fromBlocks_toBlocks (invol U p)).symm

theorem flip_x (U : M8) (p : Axes) :
    H U (revX p) = -H U p ∧ J U (revX p) = -J U p ∧ K U (revX p) = -K U p := by
  have h : bloch (revX p).1 = -bloch p.1 := by
    rw [bloch,bloch,local_neg]
    apply local_congr <;> simp [transverse,revX] <;> ring
  have h' : invol U (revX p) = -invol U p := by
    rw [invol,h,mul_neg,neg_mul]
    rfl
  rw [blocks,blocks,fromBlocks_neg,fromBlocks_inj] at h'
  exact ⟨h'.1,h'.2.2.2,h'.2.2.1⟩

theorem flip_y (U : M8) (p : Axes) :
    H U (revY p) = J U p ∧ J U (revY p) = H U p ∧ K U (revY p) = -(K U p)ᴴ := by
  have h : invol U (revY p) = switch * invol U p * switchᴴ := by
    change (outFrame (-p.2.val) * U) * bloch p.1 * (outFrame (-p.2.val) * U)ᴴ = _
    have hi : Complex.I * star Complex.I = 1 := by simp
    rw [out_flip,Matrix.smul_mul,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hi,one_smul]
    simp only [invol,conjTranspose_mul,Matrix.mul_assoc]
  rw [blocks,blocks] at h
  simp [switch,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_inj] at h
  exact ⟨h.1,h.2.2.2,h.2.2.1⟩

theorem Hcont (U : M8) : Continuous (invol U) := by
  have hy : Continuous fun p : Axes => p.2.val := continuous_subtype_val.comp continuous_snd
  have hv (i : Fin 3) : Continuous fun p : Axes => (p.1.val i : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  have hw : Continuous fun p : Axes => transverse p.1 := (hv 0).add ((hv 1).mul continuous_const)
  have hb : Continuous fun p : Axes => bloch p.1 :=
    ((hv 2).smul continuous_const).matrix_fromBlocks
      ((continuous_star.comp hw).smul continuous_const) (hw.smul continuous_const)
      ((hv 2).neg.smul continuous_const)
  have hc : Continuous fun p : Axes => cY p.2.val := (continuous_const.add hy).div_const _
  have hs : Continuous fun p : Axes => sY p.2.val :=
    ((continuous_const.sub hy).mul continuous_const).div_const _
  have hY : Continuous fun p : Axes => outFrame p.2.val :=
    (hc.smul continuous_const).matrix_fromBlocks (hs.smul continuous_const)
      (hs.neg.smul continuous_const) (hc.smul continuous_const)
  exact ((hY.matrix_mul continuous_const).matrix_mul hb).matrix_mul
    (hY.matrix_mul continuous_const).matrix_conjTranspose


theorem cH (U : M8) : Continuous (H U) := (Hcont U).matrix_submatrix Sum.inl Sum.inl
theorem cK (U : M8) : Continuous (K U) := (Hcont U).matrix_submatrix Sum.inr Sum.inl
theorem cJ (U : M8) : Continuous (J U) := (Hcont U).matrix_submatrix Sum.inr Sum.inr

def cc (u : Angles) : M4 := diagonal fun i => (Real.cos (Ang u i) : ℂ)
def ss (u : Angles) : M4 := diagonal fun i => (Real.sin (Ang u i) : ℂ)

def CSDExists : Prop :=
  ∀ V : M8, Un V → ∃ (u : Angles) (A B P Q : M4),
    Un A ∧ Un B ∧ Un P ∧ Un Q ∧
    V = diag2 A B * core (cc u) (ss u) * diag2 P Q

theorem canonical_cs (u : Angles) : CS (cc u) (ss u) := by
  have bnd (i : Fin 4) : 0 ≤ Ang u i ∧ Ang u i ≤ Real.pi/2 := by
    fin_cases i <;> simp [Ang] <;> constructor <;> linarith [u.h0,u.h1,u.h2,u.h3,u.h4]
  apply cs_diagonal (fun i => Real.cos (Ang u i)) (fun i => Real.sin (Ang u i))
  · intro i
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [(bnd i).1,Real.pi_pos],(bnd i).2⟩
  · intro i
    exact Real.sin_nonneg_of_mem_Icc ⟨(bnd i).1, by linarith [(bnd i).2,Real.pi_pos]⟩
  · intro i
    exact Real.cos_sq_add_sin_sq _

def tracePair (M : M4) : ℂ := ⟨M.trace.re,(M^3).trace.re⟩

theorem cTracePair : Continuous tracePair := by
  have hc : Continuous (fun M : M4 => M^3) := by
    simp only [pow_succ,pow_zero,Matrix.one_mul]
    exact (continuous_id.matrix_mul continuous_id).matrix_mul continuous_id
  have he : tracePair = fun M : M4 =>
      (M.trace.re : ℂ) + ((M^3).trace.re : ℂ)*Complex.I := by
    funext M
    exact (Complex.re_add_im (tracePair M)).symm
  rw [he]
  exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
    continuous_id.matrix_trace)).add ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp
    hc.matrix_trace)).mul continuous_const)

theorem tracePair_neg (M : M4) : tracePair (-M) = -tracePair M := by
  have h : (-M)^3 = -(M^3) := by rw [pow_succ,pow_two,pow_succ,pow_two,neg_mul_neg,mul_neg]
  unfold tracePair
  rw [h,trace_neg,trace_neg]
  rfl

theorem spectral_moments (u : Angles) (A : M4) (ha : Un A) :
    tracePair (A*(cc u*cc u - ss u*ss u)*Aᴴ) = moments u := by
  let d : Fin 4 → ℂ := ![(Real.cos (2*u.a):ℂ),Real.cos (2*u.b),Real.cos (2*u.c),Real.cos (2*u.d)]
  let D := diagonal d
  have hd : cc u*cc u - ss u*ss u = D := by
    simp only [cc,ss,diagonal_mul_diagonal,diagonal_sub]
    apply congrArg diagonal
    funext i
    fin_cases i <;> simp [d,Ang,Real.cos_two_mul',pow_two]
  have step (X Y : M4) : (A * X * Aᴴ) * (A * Y * Aᴴ) = A * (X * Y) * Aᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (A*X) Aᴴ A,
      show Aᴴ*A = 1 from ha,Matrix.mul_one,Matrix.mul_assoc A X Y]
  have hp : (A * D * Aᴴ)^3 = A * D^3 * Aᴴ := by
    rw [pow_succ, pow_two, pow_succ D, pow_two D, step, step]
  rw [hd,tracePair,hp,trace_mul_cycle A D,trace_mul_cycle A (D^3),
    show Aᴴ*A = 1 from ha, Matrix.one_mul, Matrix.one_mul]
  unfold D
  rw [diagonal_pow,trace_diagonal,trace_diagonal]
  simp [d,moments,Fin.sum_univ_succ,add_assoc,-Complex.ofReal_cos,
    ← Complex.ofReal_pow,← Complex.ofReal_add]


/-- Choosing a pointwise CSD does not require a continuous singular basis.
The odd moments agree with traces of continuous compressions. -/
theorem make_data (csdex : CSDExists) {U : M8} (hu : Un U) :
    ∃ d : Data, d.U = rotated U ∧ d.H = H U ∧ d.K = K U ∧ d.J = J U := by
  choose θ A B P Q ha hb hp hq hf using fun p : Axes =>
    csdex (rotated U p) (rotated_unit hu p)
  have ho (p : Axes) : obs (rotated U p) =
      fromBlocks (H U p) (K U p)ᴴ (K U p) (J U p) :=
    (obs_rotated U p).trans (blocks U p)
  have ht (p : Axes) : moments (θ p) = tracePair (H U p) ∧
      tracePair (J U p) = -moments (θ p) := by
    have h := ho p
    rw [hf p,obs_right_diag _ (hp p) (hq p),(canonical_cs (θ p)).obs_left,fromBlocks_inj] at h
    rw [← h.1,← h.2.2.2,tracePair_neg,
      spectral_moments _ _ (ha p),spectral_moments _ _ (hb p)]
    exact ⟨rfl,rfl⟩
  refine ⟨{
    U := rotated U, θ := θ, H := H U, K := K U, J := J U,
    A := A, B := B, P := P, Q := Q, C := fun p => cc (θ p), S := fun p => ss (θ p),
    cos_diag := fun _ => rfl, sin_diag := fun _ => rfl, au := ha, bu := hb, pu := hp, qu := hq,
    fact := hf, blocks := ho, cm := ?_, mx := ?_, my := ?_, inRev := ?_, outRev := ?_ },
    rfl,rfl,rfl,rfl⟩
  · rw [show (fun p => moments (θ p)) = tracePair ∘ H U from funext fun p => (ht p).1]
    exact cTracePair.comp (cH U)
  · intro p
    rw [(ht _).1,(flip_x U p).1,tracePair_neg,(ht p).1]
  · intro p
    rw [(ht _).1,(flip_y U p).1,(ht p).2]
  · intro p
    obtain ⟨h1,h2,h3⟩ := flip_x U p
    exact ⟨h1,h2,1,norm_one,by rw [one_smul,h3]⟩
  · intro p
    obtain ⟨h1,h2,h3⟩ := flip_y U p
    exact ⟨h1,h2,1,norm_one,by rw [one_smul,h3]⟩

theorem compact_s1 : CompactSpace S1 := by
  have h : {z : ℂ | ‖z‖=1} = Metric.sphere (0:ℂ) 1 := by ext; simp [Metric.mem_sphere]
  exact (isCompact_iff_compactSpace (s:={z : ℂ | ‖z‖=1})).mp (h.symm ▸ isCompact_sphere _ _)

theorem compact_s2 : CompactSpace S2 := by
  apply (isCompact_iff_compactSpace (s:={v : Fin 3 → ℝ | ∑ i, v i ^ 2 = 1})).mp
  have hc : Continuous fun v : Fin 3 → ℝ => ∑ i, v i ^ 2 :=
    continuous_finset_sum _ fun i _ => (continuous_apply _).pow _
  apply (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc (a:=(-1:ℝ)) (b:=1))).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro v hv i _
  have h : v i ^ 2 ≤ 1 := by
    rw [← show ∑ j, v j ^ 2 = 1 from hv]
    exact Finset.single_le_sum (f:=fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  constructor <;> nlinarith

theorem compact_axes : CompactSpace Axes := by
  letI := compact_s1
  letI := compact_s2
  infer_instance

theorem unit_invol {U : M8} (hu : Un U) (p : Axes) : Un (invol U p) := by
  have hz : Un (Z : M8) := diag_unitary.mpr ⟨by simp [Un], by simp [Un]⟩
  rw [← obs_rotated]
  have hv := rotated_unit hu p
  exact (hv.mul hz).mul hv.adj

/-- Every Gram witness lies in a fixed product of closed disks. This includes
singular blocks, for which the polar factor itself need not depend continuously
on the target. -/
theorem gram_bound {U : M8} (hu : Un U) (p : Axes) {R W : M4} (hr : Un R)
    (hw : Rᴴ * K U p = Wᴴ*W) (i j : Fin 4) : ‖W i j‖ ≤ 1 := by
  have hd : Un (diag2 (1 : M4) Rᴴ) := diag_unitary.mpr ⟨by simp [Un],hr.adj⟩
  have he := entry_bound (hd.mul (unit_invol hu p)) (Sum.inr j) (Sum.inl j)
  rw [blocks,diag2,fromBlocks_multiply] at he
  change ‖((0:M4) * H U p + Rᴴ*K U p) j j‖ ≤ 1 at he
  rw [Matrix.zero_mul,zero_add,hw] at he
  have hdj := (Complex.re_le_norm ((Wᴴ*W) j j)).trans he
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.re_sum,Complex.ofReal_re] at hdj
  have h : Complex.normSq (W i j) ≤ 1 := le_trans (Finset.single_le_sum
      (f:=fun k => Complex.normSq (W k j)) (fun k _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i)) hdj
  rw [← Complex.sq_norm] at h
  nlinarith


def witness (U : M8) : Set (Axes × M4 × M4) :=
  {q | q.2.1ᴴ * q.2.1 = 1 ∧ q.2.1ᴴ * K U q.1 = q.2.2ᴴ * q.2.2 ∧
    J U q.1 * q.2.1 = -(q.2.1 * H U q.1)}

theorem witness_closed (U : M8) : IsClosed (witness U) := by
  have cr : Continuous fun q : Axes × M4 × M4 => q.2.1 := continuous_snd.fst
  have cw : Continuous fun q : Axes × M4 × M4 => q.2.2 := continuous_snd.snd
  exact (isClosed_eq (cr.matrix_conjTranspose.matrix_mul cr) continuous_const).inter
    ((isClosed_eq (cr.matrix_conjTranspose.matrix_mul ((cK U).comp continuous_fst))
      (cw.matrix_conjTranspose.matrix_mul cw)).inter
      (isClosed_eq (((cJ U).comp continuous_fst).matrix_mul cr)
        (cr.matrix_mul ((cH U).comp continuous_fst)).neg))

theorem witness_compact {U : M8} (hu : Un U) : IsCompact (witness U) := by
  letI := compact_axes
  let row := (Set.univ : Set (Fin 4)).pi fun _ => Metric.closedBall (0:ℂ) 1
  let rect : Set M4 := Set.univ.pi fun _ => row
  have hc : IsCompact row := isCompact_univ_pi (fun _ => isCompact_closedBall (0:ℂ) 1)
  have hd : IsCompact rect := isCompact_univ_pi (fun _ => hc)
  apply (isCompact_univ.prod (hd.prod hd)).of_isClosed_subset (witness_closed U)
  intro q hq
  refine ⟨Set.mem_univ _, ?_, ?_⟩
  · intro i _ j _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact entry_bound hq.1 i j)
  · intro i _ j _
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact gram_bound hu _ hq.1 hq.2.1 i j)

def cover {U : M8} {d : Data} (hh : d.H = H U) (hk : d.K = K U) (hj : d.J = J U) :
    FrameCover (witness U) d where
  axes t := t.val.1
  ct := continuous_subtype_val.fst
  H t := H U t.val.1
  K t := K U t.val.1
  J t := J U t.val.1
  V t := t.val.2.1
  hH := (cH U).comp continuous_subtype_val.fst
  hK := (cK U).comp continuous_subtype_val.fst
  hJ := (cJ U).comp continuous_subtype_val.fst
  hV := continuous_subtype_val.snd.fst
  ref t := ⟨t.property.1, ⟨t.val.2.2,t.property.2.1⟩, t.property.2.2⟩
  liftH _ := by rw [hh]
  liftJ _ := by rw [hj]
  liftK _ := ⟨1,norm_one,by rw [hk,one_smul]⟩
  onto := by
    intro p
    have hr := from_csd (d.csd p) (d.au p) (d.bu p) (d.pu p) (d.qu p)
      (d.fact p) (d.blocks p)
    rw [hh,hk,hj] at hr
    obtain ⟨W,hw⟩ := hr.2.1
    exact ⟨⟨(p,_,W),hr.1,hw,hr.2.2⟩,rfl⟩

/-- No genericity or regular-fiber assumption. All axis data are built from
the original target, a pointwise CSD theorem and the indicated zero principle. -/
theorem compatible_rotated (bu : ZeroPrinciple revX revY) (csdex : CSDExists)
    (U : M8) (hu : Un U) (E : Triple) :
    ∃ (p : Axes) (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      rotated U p = diag2 A B * core (cc u) (ss u) * diag2 P Q ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧ F E (B * Aᴴ) = 0 := by
  obtain ⟨d,hd,hh,hk,hj⟩ := make_data csdex hu
  letI : CompactSpace (witness U) := isCompact_iff_compactSpace.mp (witness_compact hu)
  obtain ⟨p,B,P,Q,hb,hp,hq,hf,hm,hn,hz⟩ := compatible_csd bu (cover hh hk hj) E
  rw [hd,d.cos_diag,d.sin_diag] at hf
  exact ⟨p,d.θ p,d.A p,B,P,Q,d.au p,hb,hp,hq,hf,hm,hn,hz⟩



/-- A real SU(2) representative of the projective XZ rotation. -/
def roll (w : S1) : M8 :=
  localGate (w.val.re:ℂ) (w.val.im:ℂ) (-(w.val.im:ℂ)) (w.val.re:ℂ)

theorem roll_unit (w : S1) : Un (roll w) := by
  have he : roll w = spin w.val.re (-(w.val.im:ℂ)) := by simp [roll,spin]
  rw [he]
  apply spin_unit
  have hs : w.val.re * w.val.re + w.val.im * w.val.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,w.property,one_pow]
  simp only [map_neg,Complex.conj_ofReal,neg_mul_neg]
  exact_mod_cast hs

theorem circle_root (y : S1) : ∃ w : S1, w.val * w.val = y.val := by
  let t := y.val.arg/2
  refine ⟨⟨Complex.exp ((t:ℂ)*Complex.I),Complex.norm_exp_ofReal_mul_I t⟩,?_⟩
  have hy := Complex.norm_mul_exp_arg_mul_I y.val
  rw [y.property,Complex.ofReal_one,one_mul] at hy
  dsimp only
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,show t+t=y.val.arg by unfold t;ring,hy]

theorem real_frame (y : S1) :
    ∃ w : S1, outFrame y.val = w.val • roll w := by
  obtain ⟨w,hw⟩ := circle_root y
  have hz : w.val * conj w.val = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,w.property];norm_num
  have hr : (w.val.re:ℂ) = (w.val+conj w.val)/2 := by
    apply Complex.ext <;> simp
  have hi : (w.val.im:ℂ) = (conj w.val-w.val)*Complex.I/2 := by
    apply Complex.ext <;> simp
  have hc : cY y.val = w.val * w.val.re := by
    rw [cY,hr,← hw]
    linear_combination -(1/2:ℂ)*hz
  have hs : sY y.val = w.val * w.val.im := by
    rw [sY,hi,← hw]
    linear_combination -Complex.I/2*hz
  refine ⟨w,?_⟩
  simp only [roll,outFrame,localGate,fromBlocks_smul,smul_smul,hc,hs,mul_neg]

theorem phase_unit (w : S1) {P : M4} (hp : Un P) : Un (conj w.val • P) := by
  have hz : w.val * conj w.val = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,w.property];norm_num
  rw [Un,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,
    starRingEnd_self_apply,hz,one_smul]
  exact hp

theorem cancel_frames (U V L R : M8) (hl : Un L) (hr : Un R) (hv : L * U * R = V) :
    U = Lᴴ * V * Rᴴ := by
  rw [← hv,← Matrix.mul_assoc,← Matrix.mul_assoc,show Lᴴ*L=1 from hl,
    Matrix.one_mul,Matrix.mul_assoc,hr.right,Matrix.mul_one]

/-- Equality for the original matrix with genuine SU(2) outer rotations.
The scalar in the projective output frame is absorbed by the right pair of
CSD factors. This leaves the left relative matrix unchanged. -/
theorem compatible_original (bu : ZeroPrinciple revX revY) (csdex : CSDExists)
    (U : M8) (hu : Un U) (E : Triple) :
    ∃ (x : S2) (w : S1) (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = (roll w)ᴴ * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame x)ᴴ ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧ F E (B * Aᴴ) = 0 := by
  obtain ⟨p,u,A,B,P,Q,ha,hb,hp,hq,hf,hm,hn,hz⟩ := compatible_rotated bu csdex U hu E
  obtain ⟨w,hw⟩ := real_frame p.2
  refine ⟨p.1,w,u,A,B,conj w.val • P,conj w.val • Q,ha,hb,phase_unit w hp,phase_unit w hq,
    ?_,hm,hn,hz⟩
  apply cancel_frames _ _ _ _ (roll_unit w) (input_ok p.1).1
  have hd : diag2 (conj w.val • P) (conj w.val • Q) = conj w.val • diag2 P Q := by
    simp [diag2,fromBlocks_smul]
  have hc : conj w.val * w.val = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,w.property];norm_num
  rw [hd,Matrix.mul_smul,← hf,rotated,hw,Matrix.smul_mul,Matrix.smul_mul,smul_smul,hc,one_smul]


/-- Identify the row order used in the CSD with the physical bit order of
the instruction semantics. The first bit selects the row block. -/
def wireIso : SU8.Word.T ≃ (Fin 4 ⊕ Fin 4) where
  toFun t := if t.1 = 0 then Sum.inl (finProdFinEquiv t.2) else Sum.inr (finProdFinEquiv t.2)
  invFun t := Sum.elim (fun i => (0,finProdFinEquiv.symm i))
      (fun i => (1,finProdFinEquiv.symm i)) t
  left_inv := by
    rintro ⟨i,p⟩
    fin_cases i <;> simp
  right_inv := by
    intro t
    cases t <;> simp

def toGate (V : M8) : SU8.Word.Gate := V.submatrix wireIso wireIso
def toBlocks8 (U : SU8.Word.Gate) : M8 := U.submatrix wireIso.symm wireIso.symm

theorem toGate_blocks8 (U : SU8.Word.Gate) : toGate (toBlocks8 U) = U := by
  ext i j
  simp [toGate,toBlocks8]

theorem toGate_mul (V W : M8) : toGate (V*W) = toGate V * toGate W :=
  (submatrix_mul_equiv V W wireIso wireIso wireIso).symm

theorem toGate_adj (V : M8) : toGate Vᴴ = (toGate V)ᴴ := rfl

theorem toBlocks8_un {U : SU8.Word.Gate} (hu : U ∈ SU8.Word.SU SU8.Word.T) :
    Un (toBlocks8 U) := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hu
  rw [Un,toBlocks8,conjTranspose_submatrix,submatrix_mul_equiv,hu.1,submatrix_one_equiv]

theorem spin_tensor (a b : ℂ) :
    toGate (spin a b) = SU8.Word.spin a (-conj b) ⊗ₖ (1 : Matrix SU8.Word.P SU8.Word.P ℂ) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases i <;> fin_cases j <;>
    simp [spin,SU8.Word.spin,toGate,localGate,wireIso,Matrix.one_apply,Complex.star_def]
  split <;> simp

theorem spin_normal {a b : ℂ} (hu : Un (spin a b)) :
    Complex.normSq a + Complex.normSq b = 1 := by
  rw [Un,spin,local_adj,local_mul,local_one,localGate,localGate,fromBlocks_inj] at hu
  have h := congrArg (fun V : M4 => (V 0 0).re) hu.1
  simpa [← Complex.normSq_eq_conj_mul_self] using h

theorem spin_adj (a b : ℂ) : (spin a b)ᴴ = spin (conj a) (-b) := by
  simp [spin,local_adj]

def idle : SU8.Word.SpinData := ⟨1,0,0,0,by norm_num⟩

theorem idle_eq : SU8.Word.spinGate idle = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SU8.Word.spinGate,SU8.Word.quat,SU8.Word.spin,idle,Matrix.one_apply]

def localWord (q : SU8.Word.SpinData) : SU8.Word.Gate :=
  SU8.Word.eval (.locals q idle idle)

theorem spin_word {a b : ℂ} (hu : Un (spin a b)) :
    ∃ q : SU8.Word.SpinData, toGate (spin a b) = localWord q := by
  let t := -conj b
  have hu' : Complex.normSq a + Complex.normSq t = 1 := by
    simpa [t] using spin_normal hu
  have h : a.re^2 + t.im^2 + t.re^2 + a.im^2 = 1 := by
    simp only [Complex.normSq_apply] at hu'
    linarith
  refine ⟨⟨a.re,t.im,t.re,a.im,h⟩,?_⟩
  rw [spin_tensor,localWord,SU8.Word.eval,idle_eq,one_kronecker_one]
  simp only [SU8.Word.spinGate,SU8.Word.quat,Complex.re_add_im]
  rfl

theorem input_word (x : S2) :
    ∃ q : SU8.Word.SpinData, toGate (inFrame x)ᴴ = localWord q := by
  have hu := (input_ok x).1.adj
  rw [inFrame,spin_adj] at hu ⊢
  exact spin_word hu

theorem output_word (w : S1) :
    ∃ q : SU8.Word.SpinData, toGate (roll w)ᴴ = localWord q := by
  have hu := (roll_unit w).adj
  have he : roll w = spin w.val.re (-(w.val.im:ℂ)) := by simp [roll,spin]
  rw [he,spin_adj] at hu ⊢
  exact spin_word hu

/-- The two outer rotations in the compatible CSD are actual local letters
of the circuit language. The remaining two block-diagonal factors and core
are still displayed explicitly, in the same wire order. -/
theorem compatible_wires (bu : ZeroPrinciple revX revY) (csdex : CSDExists)
    (U : SU8.Word.Gate) (hu : U ∈ SU8.Word.SU SU8.Word.T) (E : Triple) :
    ∃ (q r : SU8.Word.SpinData) (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = localWord q * toGate (diag2 A B) * toGate (core (cc u) (ss u)) *
        toGate (diag2 P Q) * localWord r ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧ F E (B * Aᴴ) = 0 := by
  obtain ⟨x,w,u,A,B,P,Q,ha,hb,hp,hq,hf,hm,hn,hz⟩ :=
    compatible_original bu csdex (toBlocks8 U) (toBlocks8_un hu) E
  obtain ⟨q,hq'⟩ := output_word w
  obtain ⟨r,hr'⟩ := input_word x
  refine ⟨q,r,u,A,B,P,Q,ha,hb,hp,hq,?_,hm,hn,hz⟩
  have h := congrArg toGate hf
  simpa only [toGate_blocks8,toGate_mul,hq',hr',Matrix.mul_assoc] using h

end SU8.Rotation
