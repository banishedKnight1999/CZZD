import Mathlib.Analysis.Normed.Module.FiniteDimension
import SU8.Word
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import SU8.Fiber
import SU8.Compatibility
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Sqrt

/-! Actual three-wire words. The native slice has unconstrained spectator
frames. The compensated slice has the sphere factors of (10.2).
All equations are matrix equalities, with no quotient by global phase. -/
open Matrix SU8.Word
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.Reconstruct
abbrev M := Matrix B B ℂ
abbrev D := Matrix P P ℂ
abbrev Circle := {z : ℂ // ‖z‖ = 1}
abbrev Full := {q : ℂ × ℂ // Complex.normSq q.1 + Complex.normSq q.2 = 1}
abbrev Reduced := {q : ℝ × ℂ // q.1 ^ 2 + Complex.normSq q.2 = 1}

def oneC : Circle := ⟨1, norm_one⟩
def times (a b : Circle) : Circle :=
  ⟨a.val * b.val, by rw [norm_mul,a.property,b.property,one_mul]⟩
def rotZ (z : Circle) : M := diagonal (pick z.val)
def rotY (z : Circle) : Full := ⟨(z.val.re,z.val.im),by
  have h := z.property
  simp only [Complex.normSq_ofReal]
  exact (Complex.sq_norm _).symm.trans (by rw [h, one_pow])⟩
def full (q : Reduced) : Full :=
  ⟨(q.val.1,q.val.2), by simpa only [Complex.normSq_ofReal,pow_two] using q.property⟩
def frame (q : Full) := spin q.val.1 q.val.2
def packet (q : Full) : SpinData where
  w := q.val.1.re
  x := q.val.2.im
  y := q.val.2.re
  z := q.val.1.im
  unit := by
    have h := q.property
    simp only [Complex.normSq_apply] at h
    linarith

theorem packet_eval (q : Full) : spinGate (packet q) = frame q := by
  simp only [spinGate,packet,quat,frame,Complex.re_add_im]

theorem conj_unit (z : Circle) : conj z.val * z.val = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm,z.property]
  norm_num

theorem rotZ_one : rotZ oneC = 1 := by
  have h : pick oneC.val = fun _ => 1 := by funext i; simp [pick,oneC]
  rw [rotZ,h,diagonal_one]

theorem rotZ_mul (x y : Circle) : rotZ x * rotZ y = rotZ (times x y) := by
  rw [rotZ,rotZ,diagonal_mul_diagonal]
  unfold rotZ
  apply congrArg (fun d : B → ℂ => diagonal d)
  funext i
  by_cases he : i=0 <;> simp [pick,times,Complex.star_def,he]

def advance (q : Full) (z : Circle) : Full :=
  ⟨(q.val.1*z.val,q.val.2*conj z.val),by
    rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,
      ← Complex.sq_norm z.val,z.property,one_pow,mul_one,mul_one]; exact q.property⟩

theorem advance_eq (q : Full) (z : Circle) :
    frame q * rotZ z = frame (advance q z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,advance,spin,rotZ,pick,Complex.star_def,mul_diagonal]

def argument (a : ℂ) : Circle :=
  if ha : a = 0 then oneC else
  ⟨a / ‖a‖, by simp [norm_div,div_self (norm_ne_zero_iff.mpr ha)]⟩

theorem recover_argument (a : ℂ) : (argument a).val * ↑‖a‖ = a := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [argument,dif_neg ha]
    exact div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr ha))

def shrink (q : Full) : Reduced :=
  ⟨(‖q.val.1‖,conj (argument q.val.1).val * q.val.2),by
    have h := (argument q.val.1).property
    rw [Complex.normSq_mul, Complex.normSq_conj, ← Complex.sq_norm (argument q.val.1).val,
        h,one_pow,one_mul,Complex.sq_norm]
    exact q.property⟩

theorem shrink_eq (q : Full) :
    frame q = rotZ (argument q.val.1) * frame (full (shrink q)) := by
  let z := argument q.val.1
  have h : z.val * ↑‖q.val.1‖ = q.val.1 := recover_argument _
  have hc := congrArg (starRingEnd ℂ) h
  simp only [map_mul,Complex.conj_ofReal] at hc
  have he := conj_unit z
  have hf : z.val * conj z.val = 1 := (mul_comm _ _).trans he
  change frame q = rotZ z * frame (full (shrink q))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,spin,rotZ,full,shrink,pick,Complex.star_def,diagonal_mul,
      ← mul_assoc, ← show z = argument q.val.1 from rfl, he,hf,h,hc]


/-- Incoming phase at position i. The next unrestricted frame absorbs the
last phase; subsequent real rotations are untouched. -/
def feed {n : ℕ} (v : Fin n → Full) : ℕ → Circle
| 0 => oneC
| i+1 => if hi : i < n then argument (advance (v ⟨i,hi⟩) (feed v i)).val.1 else oneC

def reduced {n : ℕ} (v : Fin n → Full) (i : Fin n) : Reduced :=
  shrink (advance (v i) (feed v i.val))

def wire {n : ℕ} (v : Fin n → Full) (endGate : Full) (tail : ℕ → Full) (i : ℕ) : Full :=
  if hi : i < n then v ⟨i,hi⟩ else if i = n then endGate else tail i

def trimmed {n : ℕ} (v : Fin n → Full) : Fin n → Full := fun i => full (reduced v i)

theorem feed_eq {n : ℕ} (v : Fin n → Full) (q : Full) (tail : ℕ → Full) (i : ℕ) :
    frame (wire v q tail i) * rotZ (feed v i) =
    rotZ (feed v (i+1)) * frame (wire (trimmed v) (advance q (feed v n)) tail i) := by
  by_cases hi : i < n
  · simp only [wire,dif_pos hi,feed,trimmed,reduced,advance_eq]
    exact shrink_eq _
  · simp only [wire,dif_neg hi,feed,rotZ_one,Matrix.one_mul]
    by_cases e : i = n
    · subst i
      simp [advance_eq]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      simp only [if_neg e,feed,dif_neg (show ¬ k < n by omega),rotZ_one,Matrix.mul_one]

def spinId : SpinData := ⟨1,0,0,0,by norm_num⟩
def spinG : SpinData := ⟨1/2,-1/2,-1/2,1/2,by norm_num⟩

theorem id_eval : spinGate spinId = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinGate,spinId,quat,spin,Matrix.one_apply]

/-- A quarter-turn circle is represented without choosing a branch of sqrt. -/
def quarter : Circle := ⟨(Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * Complex.I,by
  apply (sq_eq_sq₀ (norm_nonneg _) (zero_le_one)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]⟩

theorem quarter_conj : (-Complex.I)*quarter.val = conj quarter.val := by
  let r : ℝ := Real.sqrt 2 / 2
  change -Complex.I * ((r:ℂ) + r * Complex.I) = conj ((r:ℂ) + r * Complex.I)
  rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_add,
    neg_mul, neg_mul, mul_left_comm,Complex.I_mul_I]
  ring

def e12 : T ≃ T := Equiv.refl _
def e13 : T ≃ T := Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm B B)
def e23 : T ≃ T where
  toFun t := (t.2.1,t.2.2,t.1)
  invFun t := (t.2.2,t.1,t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def edge (e : T ≃ T) (x : Circle) : Letter :=
  .edge e x.val.re x.val.im (by
    simpa only [pow_two,Complex.normSq_apply] using
      (show Complex.normSq x.val = 1 by rw [← Complex.sq_norm,x.property,one_pow]))

def tensor (a b c : M) : Gate := a ⊗ₖ (b ⊗ₖ c)

theorem tensor_mul (a b c x y z : M) :
    tensor a b c * tensor x y z = tensor (a*x) (b*y) (c*z) := by
  unfold tensor
  rw [← mul_kronecker_mul,← mul_kronecker_mul]

def diag3 (x y z : Circle) := tensor (rotZ x) (rotZ y) (rotZ z)

theorem diag3_exp (x y z : Circle) :
    diag3 x y z = diagonal (fun t : T =>
      pick x.val t.1 * (pick y.val t.2.1 * pick z.val t.2.2)) := by
  unfold diag3 tensor rotZ
  rw [diagonal_kronecker_diagonal,diagonal_kronecker_diagonal]

theorem diag3_one : diag3 oneC oneC oneC = 1 := by
  simp only [diag3,tensor,rotZ_one,one_kronecker_one]

theorem diag_comm (f : T → ℂ) (x y z : Circle) :
    diagonal f * diag3 x y z = diag3 x y z * diagonal f := by
  rw [diag3_exp,diagonal_mul_diagonal,diagonal_mul_diagonal]
  apply congrArg (fun d : T → ℂ => diagonal d)
  funext i
  exact mul_comm _ _

theorem edge_comm (p : T ≃ T) (u x y z : Circle) :
    eval (edge p u) * diag3 x y z = diag3 x y z * eval (edge p u) :=
  diag_comm _ _ _ _

theorem edge_diag (p : T ≃ T) (z : Circle) :
    eval (edge p z) = diagonal fun t : T =>
      if (p t).1 = (p t).2.1 then z.val else conj z.val := by
  unfold edge eval zz
  apply congrArg (fun d : T → ℂ => diagonal d)
  funext t
  split
  · exact Complex.re_add_im _
  · have h := congrArg (starRingEnd ℂ) (Complex.re_add_im z.val)
    simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
      mul_neg,sub_eq_add_neg] using h

theorem fixed_compensation :
    eval (edge e12 quarter) = diag3 quarter oneC oneC * fixedC := by
  rw [edge_diag,diag3_exp,fixedC,diagonal_mul_diagonal]
  apply congrArg (fun d : T → ℂ => diagonal d)
  funext t
  obtain ⟨i,j,k⟩ := t
  have hc : conj quarter.val * Complex.I = quarter.val := by
    rw [← quarter_conj,neg_mul,mul_comm Complex.I, neg_mul,mul_assoc,Complex.I_mul_I]
    ring
  have hd : quarter.val*(-Complex.I) = conj quarter.val := by rw [mul_comm,quarter_conj]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [oneC,e12,pick,Complex.star_def,hc,hd]

/-- Four full spheres, thirteen initially full spectator frames, and
twenty-five circles. The fields for edges 12, 13 and 23 are in temporal order. -/
structure Shape (A : Type) where
  in1 : Full
  mid3 : Full
  out2 : Full
  out3 : Full
  v2 : Fin 8 → A
  v3 : Fin 5 → A
  outY : Circle
  outZ : Circle
  y6 : Circle
  y7 : Circle
  p12 : Fin 6 → Circle
  p13 : Fin 7 → Circle
  p23 : Fin 8 → Circle

abbrev Native := Shape Full
abbrev QIS63 := Shape Reduced

def normalize (g : Native) : QIS63 where
  in1 := g.in1
  mid3 := advance g.mid3 (feed g.v3 5)
  out2 := advance g.out2 (feed g.v2 8)
  out3 := g.out3
  v2 := reduced g.v2
  v3 := reduced g.v3
  outY := g.outY
  outZ := times g.outZ quarter
  y6 := g.y6
  y7 := g.y7
  p12 := g.p12
  p13 := g.p13
  p23 := g.p23

def widen (g : QIS63) : Native where
  in1 := g.in1
  mid3 := g.mid3
  out2 := g.out2
  out3 := g.out3
  v2 i := full (g.v2 i)
  v3 i := full (g.v3 i)
  outY := g.outY
  outZ := g.outZ
  y6 := g.y6
  y7 := g.y7
  p12 := g.p12
  p13 := g.p13
  p23 := g.p23


def first (g : Native) (i : ℕ) : SpinData :=
  if i=0 then packet g.in1 else if i=8 then packet (advance (rotY g.outY) g.outZ)
  else if i=3 ∨ i=5 then spinG else spinId

def second (g : Native) := wire g.v2 g.out2 (fun _ => g.in1)
def third (g : Native) := wire g.v3 g.mid3
  (fun i => if i=6 then rotY g.y6 else if i=7 then rotY g.y7 else g.out3)

def localLetter (g : Native) (i : ℕ) : Letter :=
  .locals (first g i) (packet (second g i)) (packet (third g i))

def pre (i : ℕ) := if i=7 ∨ i=8 then quarter else oneC
def post (i : ℕ) := if i=6 ∨ i=7 ∨ i=8 then quarter else oneC

def beforeGauge (g : Native) (i : ℕ) := diag3 (pre i) (feed g.v2 i) (feed g.v3 i)
def afterGauge (g : Native) (i : ℕ) := diag3 (post i) (feed g.v2 i) (feed g.v3 i)

theorem first_step (g : Native) (i : ℕ) :
    spinGate (first g i) * rotZ (post i) =
    rotZ (pre (i+1)) * spinGate (first (widen (normalize g)) i) := by
  by_cases h : i = 8
  · subst i
    simp only [first,show ¬8 = (0:ℕ) by decide, if_false, if_true,
      packet_eval,← advance_eq, Matrix.mul_assoc,rotZ_mul]
    simp [post, pre, rotZ_one, widen, normalize]
  by_cases k : i=6 ∨ i=7
  · rcases k with rfl|rfl <;> simp [first,id_eval,pre,post]
  · have h₁ : pre (i+1) = oneC := if_neg (by omega)
    have h₂ : post i = oneC := if_neg (by omega)
    simp [h₁,h₂,rotZ_one,first,h,widen,normalize]

theorem step_locals (g : Native) (i : ℕ) :
    eval (localLetter g i) * afterGauge g i =
      beforeGauge g (i+1) * eval (localLetter (widen (normalize g)) i) := by
  have h₂ : frame (second g i) * rotZ (feed g.v2 i) =
      rotZ (feed g.v2 (i+1)) * frame (second (widen (normalize g)) i) :=
    feed_eq g.v2 g.out2 (fun _ => g.in1) i
  have h₃ : frame (third g i) * rotZ (feed g.v3 i) =
      rotZ (feed g.v3 (i+1)) * frame (third (widen (normalize g)) i) :=
    feed_eq g.v3 g.mid3
      (fun k => if k=6 then rotY g.y6 else if k=7 then rotY g.y7 else g.out3) i
  have local_exp (u : Native) : eval (localLetter u i) =
      tensor (spinGate (first u i)) (frame (second u i)) (frame (third u i)) := by
    simp only [localLetter,eval,tensor,packet_eval]
  rw [local_exp,local_exp,beforeGauge,afterGauge,diag3,diag3,
      tensor_mul,tensor_mul,first_step,h₂,h₃]

theorem word_append (a b : List Letter) : word (a ++ b) = word b * word a := by
  induction a with
  | nil => simp [word]
  | cons x xs ih => simp only [List.cons_append,word,ih,Matrix.mul_assoc]

theorem word_one (x : Letter) : word [x] = eval x := by simp [word]

theorem join {X₁ X₂ Y₁ Y₂ d e f : Gate}
    (hY : Y₁ * e = f * Y₂) (hX : X₁ * d = e * X₂) :
    (Y₁ * X₁) * d = f * (Y₂ * X₂) := by
  rw [Matrix.mul_assoc,hX,← Matrix.mul_assoc,hY, Matrix.mul_assoc]

def phase12 (g : Native) (comp : Bool) (i : ℕ) : List Letter :=
  if i=7 then [] else if i=6 then
    (if comp then [.compensation] else [edge e12 quarter])
  else [edge e12 (g.p12 (if i=8 then 5 else Fin.ofNat' _ (i-1)))]

def phase13 (g : Native) (i : ℕ) : List Letter :=
  if i=3 then [] else [edge e13 (g.p13 (Fin.ofNat' _ (if i < 3 then i-1 else i-2)))]

def interactions (g : Native) (comp : Bool) (i : ℕ) :=
  phase12 g comp i ++ phase13 g i ++ [edge e23 (g.p23 (Fin.ofNat' _ (i-1)))]

theorem step12 (g : Native) (i : ℕ) :
    word (phase12 g false i) * beforeGauge g i =
      afterGauge g i * word (phase12 (widen (normalize g)) true i) := by
  by_cases h : i = 6
  · subst i
    let y := feed g.v2 6
    let z := feed g.v3 6
    change word [edge e12 quarter] * diag3 oneC y z =
      diag3 quarter y z * word [.compensation]
    have hC : fixedC * diag3 oneC y z = diag3 oneC y z * fixedC :=
      diag_comm _ _ _ _
    rw [word_one,word_one,fixed_compensation,Matrix.mul_assoc,hC,← Matrix.mul_assoc]
    simp only [eval,diag3,tensor_mul,rotZ_one,Matrix.mul_one,Matrix.one_mul]
  have eq : pre i = post i := by unfold pre post; simp [h]
  simp only [phase12,if_neg h,beforeGauge,afterGauge,eq]
  by_cases h7 : i=7
  · simp [h7, word]
  · simp only [if_neg h7,word_one]
    exact edge_comm _ _ _ _ _

theorem step13 (g : Native) (i : ℕ) :
    word (phase13 g i) * afterGauge g i =
      afterGauge g i * word (phase13 (widen (normalize g)) i) := by
  by_cases h : i=3
  · simp [phase13,h,word]
  · simp only [phase13,if_neg h,word_one]
    exact edge_comm _ _ _ _ _

theorem step_edges (g : Native) (i : ℕ) :
    word (interactions g false i) * beforeGauge g i =
      afterGauge g i * word (interactions (widen (normalize g)) true i) := by
  simp only [interactions,word_append,word_one]
  exact join (edge_comm _ _ _ _ _) (join (step13 g i) (step12 g i))


def slice (g : Native) (comp : Bool) (i : ℕ) :=
  interactions g comp i ++ [localLetter g i]

def program (g : Native) (comp : Bool) : ℕ → List Letter
| 0 => [localLetter g 0]
| i+1 => program g comp i ++ slice g comp (i+1)

theorem step_slice (g : Native) (i : ℕ) :
    word (slice g false i) * beforeGauge g i =
    beforeGauge g (i+1) * word (slice (widen (normalize g)) true i) := by
  simp only [slice,word_append,word_one]
  exact join (step_locals g i) (step_edges g i)

theorem encode_prefix (g : Native) (i : ℕ) :
    word (program g false i) =
    beforeGauge g (i+1) * word (program (widen (normalize g)) true i) := by
  induction i with
  | zero =>
    have h : afterGauge g 0 = 1 := by simp [afterGauge,post,feed,diag3_one]
    simp only [program,word_one]
    simpa only [h,Matrix.mul_one] using step_locals g 0
  | succ i ih =>
    rw [program,program,word_append,word_append,ih,← Matrix.mul_assoc,
      step_slice,Matrix.mul_assoc]

def decode (x : QIS63) := word (program (widen x) true 8)
def execute (g : Native) := word (program g false 8)

theorem exact_encode (g : Native) : execute g = decode (normalize g) := by
  have h : beforeGauge g 9 = 1 := by
    have he {n : ℕ} (v : Fin n → Full) (hn : n ≤ 8) : feed v 9 = oneC := by
      rw [feed,dif_neg (by omega)]
    rw [beforeGauge,he g.v2 (by decide),he g.v3 (by decide)]
    exact diag3_one
  rw [execute,encode_prefix,h,Matrix.one_mul,decode]

set_option maxRecDepth 8000 in
theorem decode_special (x : QIS63) :
    (decode x)ᴴ * decode x = 1 ∧ (decode x).det = 1 := by
  unfold decode
  exact word_identities (program (widen x) true 8)


/-! Compactness of the *specific* restricted word image. No regularity of
the axis choice, root choice, or phase-normalization algorithm is needed. -/
theorem compactFull : CompactSpace Full := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0:ℂ × ℂ) 1).of_isClosed_subset ?_ ?_
  · apply isClosed_eq _ continuous_const
    simp only [← Complex.sq_norm]
    fun_prop
  · rintro ⟨a,b⟩ h
    change Complex.normSq a + Complex.normSq b = 1 at h
    rw [← Complex.sq_norm, ← Complex.sq_norm] at h
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    constructor <;> dsimp <;> nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖b‖]

theorem compactReduced : CompactSpace Reduced := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0:ℝ × ℂ) 1).of_isClosed_subset ?_ ?_
  · apply isClosed_eq _ continuous_const
    simp only [← Complex.sq_norm]
    fun_prop
  · rintro ⟨a,b⟩ h
    change a^2 + Complex.normSq b = 1 at h
    rw [← Complex.sq_norm] at h
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    simp only [Real.norm_eq_abs,abs_le]
    constructor
    · constructor <;> nlinarith [sq_nonneg ‖b‖]
    · nlinarith [sq_nonneg a]

theorem compactCircle : CompactSpace Circle := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
    (isClosed_eq continuous_norm continuous_const) ?_
  intro z h
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_eq h

abbrev Param := (Full × Full × Full × Full) × (Fin 8 → Reduced) × (Fin 5 → Reduced) ×
  (Circle × Circle × Circle × Circle) × (Fin 6 → Circle) × (Fin 7 → Circle) × (Fin 8 → Circle)

def layout (u : Param) : QIS63 :=
  ⟨u.1.1,u.1.2.1,u.1.2.2.1,u.1.2.2.2,u.2.1,u.2.2.1,
    u.2.2.2.1.1,u.2.2.2.1.2.1,u.2.2.2.1.2.2.1,u.2.2.2.1.2.2.2,
    u.2.2.2.2.1,u.2.2.2.2.2.1,u.2.2.2.2.2.2⟩

theorem layout_surj : Function.Surjective layout := by
  intro x
  exact ⟨((x.in1,x.mid3,x.out2,x.out3),x.v2,x.v3,
    (x.outY,x.outZ,x.y6,x.y7),x.p12,x.p13,x.p23),rfl⟩

attribute [local fun_prop] Complex.continuous_conj

theorem continuous_frame : Continuous frame := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame,spin] <;> fun_prop

theorem continuous_edge (e : T ≃ T) : Continuous (fun z => eval (edge e z)) := by
  apply continuous_matrix
  intro i j
  simp only [edge_diag,diagonal_apply]
  split_ifs <;> fun_prop

theorem continuous_tensor {X : Type} [TopologicalSpace X] {a b c : X → M}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x => tensor (a x) (b x) (c x)) := by
  apply continuous_matrix
  intro i j
  simp only [tensor,kroneckerMap_apply]
  exact (ha.matrix_elem _ _).mul ((hb.matrix_elem _ _).mul (hc.matrix_elem _ _))

def unpack (u : Param) := widen (layout u)

theorem continuous_local (i : ℕ) :
    Continuous (fun u => eval (localLetter (unpack u) i)) := by
  simp only [localLetter,eval,packet_eval]
  apply continuous_tensor
  · by_cases h0 : i=0
    · simp only [first,h0,if_true,packet_eval]
      apply continuous_frame.comp
      unfold unpack widen layout
      fun_prop
    by_cases h8 : i=8
    · simp only [first,if_neg h0,if_pos h8,packet_eval]
      apply continuous_frame.comp
      simp only [unpack,widen,layout,rotY,advance]
      fun_prop
    · simp only [first,if_neg h0,if_neg h8]
      exact continuous_const
  · apply continuous_frame.comp
    by_cases h : i < 8
    · simp only [second,wire,dif_pos h,unpack,widen,layout,full]
      fun_prop
    · simp only [second,wire,dif_neg h,unpack,widen,layout]
      by_cases e : i=8 <;> simp only [e,if_false,if_true] <;> fun_prop
  · apply continuous_frame.comp
    by_cases h : i < 5
    · simp only [third,wire,dif_pos h,unpack,widen,layout,full]
      fun_prop
    · simp only [third,wire,dif_neg h,unpack,widen,layout,rotY]
      split_ifs <;> fun_prop


theorem continuous_interactions (i : ℕ) :
    Continuous (fun u => word (interactions (unpack u) true i)) := by
  simp only [interactions,word_append,word_one]
  apply Continuous.matrix_mul
  · apply (continuous_edge e23).comp
    simp only [unpack,widen,layout]
    fun_prop
  apply Continuous.matrix_mul
  · by_cases h : i=3
    · simp only [phase13,if_pos h]; exact continuous_const
    simp only [phase13,if_neg h,word_one]
    apply (continuous_edge e13).comp
    simp only [unpack,widen,layout]
    fun_prop
  · by_cases h : i=7
    · simp only [phase12,if_pos h]; exact continuous_const
    by_cases k : i=6
    · simp only [phase12,if_neg h,if_pos k]; exact continuous_const
    simp only [phase12,if_neg h,if_neg k,word_one]
    apply (continuous_edge e12).comp
    simp only [unpack,widen,layout]
    fun_prop

theorem continuous_program (i : ℕ) :
    Continuous (fun u => word (program (unpack u) true i)) := by
  induction i with
  | zero =>
    simp only [program,word_one]
    exact continuous_local 0
  | succ i ih =>
    simp only [program,slice,word_append,word_one]
    exact ((continuous_local _).matrix_mul (continuous_interactions _)).matrix_mul ih

theorem compact_image : IsCompact (Set.range decode) := by
  letI := compactFull
  letI := compactReduced
  letI := compactCircle
  have eq : Set.range decode = Set.range (decode ∘ layout) := by
    rw [Set.range_comp,Set.range_eq_univ.mpr layout_surj,Set.image_univ]
  rw [eq]
  have h : Continuous (decode ∘ layout) := by
    unfold Function.comp decode
    exact continuous_program 8
  exact isCompact_range h

theorem exact_of_closure {W : Gate} (h : W ∈ closure (Set.range execute)) :
    ∃ x : QIS63, decode x = W := by
  have hs : Set.range execute ⊆ Set.range decode := by
    rintro _ ⟨g,rfl⟩
    exact ⟨normalize g,(exact_encode g).symm⟩
  exact (closure_minimal hs compact_image.isClosed) h


/-! Working in the computational order B × (B × B), avoid any implicit
permutation of the four spectator sectors. -/
def pzero : M := !![1,0;0,0]
def pone : M := !![0,0;0,1]
def ctrl (a b : D) : Gate := pzero ⊗ₖ a + pone ⊗ₖ b
def front (a : M) : Gate := a ⊗ₖ (1:D)
def back (a : D) : Gate := (1:M) ⊗ₖ a

theorem ctrl_mul (a b c d : D) :
    ctrl a b * ctrl c d = ctrl (a*c) (b*d) := by
  have h00 : pzero * pzero = pzero := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,Matrix.mul_apply,Fin.sum_univ_two]
  have h01 : pzero * pone = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h10 : pone * pzero = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.mul_apply,Fin.sum_univ_two]
  have h11 : pone * pone = pone := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pone,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [ctrl,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    h00,h01,h10,h11,zero_kronecker,zero_add,add_zero]

theorem back_ctrl (w : D) : back w = ctrl w w := by
  have h : pzero + pone = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pzero,pone,Matrix.one_apply]
  rw [back,ctrl,← add_kronecker,h]

theorem front_mul (a b : M) : front a * front b = front (a*b) := by
  simp only [front,← mul_kronecker_mul,Matrix.mul_one]

theorem back_mul (a b : D) : back a * back b = back (a*b) := by
  simp only [back,← mul_kronecker_mul,Matrix.mul_one]

theorem front_one : front 1 = 1 := one_kronecker_one
theorem back_one : back 1 = 1 := one_kronecker_one

theorem front_back (a : M) (b : D) : front a * back b = a ⊗ₖ b := by
  simp only [front,back,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem back_front (a : M) (b : D) : back b * front a = front a * back b := by
  simp only [front,back,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

def sectors (h : P → M) : Gate :=
  Matrix.of fun i j => if i.2=j.2 then h i.2 i.1 j.1 else 0

theorem sector_mul (a b : P → M) :
    sectors a * sectors b = sectors (fun k => a k * b k) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [sectors,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  by_cases h : i.2 = j.2
  · simp only [h,if_true,Matrix.mul_apply]
  · simp only [h,if_false,mul_zero,Finset.sum_const_zero]

theorem sector_tensor (a : M) (d : P → ℂ) :
    a ⊗ₖ diagonal d = sectors (fun k => d k • a) := by
  ext i j
  by_cases h : i.2=j.2 <;>
    simp [sectors,kroneckerMap_apply,diagonal_apply,h,mul_comm]

theorem sector_front (a : M) : front a = sectors (fun _ => a) := by
  simpa only [front,diagonal_one,one_smul] using sector_tensor a (fun _ => 1)

theorem sector_ctrl (f g : P → ℂ) :
    ctrl (diagonal f) (diagonal g) = sectors (fun k => !![f k,0;0,g k]) := by
  rw [ctrl,sector_tensor,sector_tensor]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> by_cases h : a=b <;>
    simp [sectors,pzero,pone,h]

def realSpin (c : ℂ) : M := !![c.re, -(c.im:ℂ); c.im, c.re]
def center (c : P → ℂ) := sectors (fun k => realSpin (c k))

theorem center_kronecker (c : P → ℂ) :
    center c = (1:M) ⊗ₖ diagonal (fun k => ((c k).re:ℂ)) +
      (!![0,-1;1,0]:M) ⊗ₖ diagonal (fun k => ((c k).im:ℂ)) := by
  rw [sector_tensor,sector_tensor]
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;> by_cases h : a=b <;>
    simp [center,realSpin,sectors,Matrix.one_apply,h]

theorem center_comm (c v : P → ℂ) :
    back (diagonal v) * center c = center c * back (diagonal v) := by
  rw [back,sector_tensor,center,sector_mul,sector_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]


def flip (z : Circle) : Circle := ⟨conj z.val,by simp [z.property]⟩
def imaginary : Circle := ⟨Complex.I,Complex.norm_I⟩
def G : M := spinGate spinG

theorem middle_phase (c : ℂ) :
    G * !![quarter.val * conj c,0;0,conj (quarter.val * conj c)] * G =
    rotZ imaginary * realSpin c * rotZ quarter := by
  have h₂ : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [h₂,rotZ,pick,imaginary,realSpin,quarter,G,spinGate,spinG,quat,spin,
      mul_diagonal,diagonal_mul,Matrix.mul_apply,Fin.sum_univ_two,
      diagonal_apply,Complex.star_def] <;> ring

theorem merge_phase (c : P → ℂ) :
    front G * ctrl (diagonal (fun k => quarter.val * conj (c k)))
      (diagonal (fun k => conj (quarter.val * conj (c k)))) * front G =
    front (rotZ imaginary) * center c * front (rotZ quarter) := by
  simp only [sector_front,sector_ctrl,center,sector_mul,middle_phase]

theorem rotZ_inverse (z : Circle) : rotZ (flip z) * rotZ z = 1 := by
  have eq : times (flip z) z = oneC := Subtype.ext (conj_unit z)
  rw [rotZ_mul,eq,rotZ_one]

def branch (z : Circle) (k : B) : ℂ := pick z.val k
def zz2 (z : Circle) : D := diagonal (fun k => if k.1=k.2 then z.val else conj z.val)
def paired (x y : Circle) : P → ℂ := fun k => branch x k.1 * branch y k.2

theorem paired_flip (x y : Circle) :
    paired (flip x) (flip y) = fun k => conj (paired x y k) := by
  funext k
  by_cases h : k.1=0 <;> by_cases l : k.2=0 <;>
    simp [paired,branch,flip,pick,Complex.star_def,h,l]

theorem paired_rot (x y : Circle) :
    rotZ x ⊗ₖ rotZ y = diagonal (paired x y) := by
  rw [rotZ,rotZ,diagonal_kronecker_diagonal]
  rfl

theorem center_from_pairs (c : P → ℂ) (p q : Circle)
    (hp : ∀ k, paired p q k = quarter.val * conj (c k)) :
    front G * ctrl (rotZ p ⊗ₖ rotZ q) (rotZ (flip p) ⊗ₖ rotZ (flip q)) * front G =
    front (rotZ imaginary) * center c * front (rotZ quarter) := by
  rw [paired_rot,paired_rot,paired_flip,funext hp,merge_phase]


def dual (u x : Circle) :=
  ctrl (rotZ u ⊗ₖ rotZ x) (rotZ (flip u) ⊗ₖ rotZ (flip x))

theorem dual_eval (u x : Circle) :
    eval (edge e13 x) * eval (edge e12 u) = dual u x := by
  rw [dual,paired_rot,paired_rot,paired_flip,sector_ctrl,edge_diag,edge_diag,
    diagonal_mul_diagonal]
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a=b
  · subst b
    obtain ⟨k,l⟩ := a
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [diagonal_apply,sectors,paired,branch,pick,Complex.star_def,e13,e12,mul_comm] <;> intro he <;> exact False.elim (by revert he; decide)
  · have hh : (i,a) ≠ (j,b) := fun e => h (congrArg Prod.snd e)
    simp [diagonal_apply,sectors,h,hh]

theorem spectator_eval (z : Circle) : eval (edge e23 z) = back (zz2 z) := by
  rw [edge_diag,back,zz2,← diagonal_one,diagonal_kronecker_diagonal]
  simp [e23]

theorem spectator_comm (u x z : Circle) :
    back (zz2 z) * dual u x = dual u x * back (zz2 z) := by
  rw [← spectator_eval,← dual_eval,edge_diag,edge_diag,edge_diag,
    diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
  apply congrArg (fun d : T → ℂ => diagonal d)
  funext t
  exact mul_comm _ _

def slab (u x z : Circle) := back (zz2 z) * dual u x

theorem slab_eval (u x z : Circle) :
    word [edge e12 u,edge e13 x,edge e23 z] = slab u x z := by
  simp only [word,Matrix.one_mul,Matrix.mul_assoc,dual_eval,spectator_eval,slab]

/-- The two one-qubit identities used on each spectator. -/
structure Branch (L K R : M) (u v p : Circle) : Prop where
  plus : L * rotZ u * K * rotZ v * R = rotZ p
  minus : L * rotZ (flip u) * K * rotZ (flip v) * R = rotZ (flip p)

theorem branch_build {L K R A B' C : M} {u v p x y q : Circle}
    (h : Branch L K R u v p) (k : Branch A B' C x y q) :
    back (L ⊗ₖ A) * dual u x * back (K ⊗ₖ B') * dual v y * back (R ⊗ₖ C) =
    dual p q := by
  simp only [back_ctrl,dual,ctrl_mul,← mul_kronecker_mul,h.plus,h.minus,k.plus,k.minus]


theorem center_layers {L K R EL ER : D} {u v x y p q a b : Circle} {c : P → ℂ}
    (hl : L * zz2 a = EL * L) (hr : zz2 b * R = R * ER)
    (hj : back L * dual u x * back K * dual v y * back R = dual p q)
    (hp : ∀ k, paired p q k = quarter.val * conj (c k)) :
    (front G * back L) * slab u x a * back K * slab v y b * (back R * front G) =
    back EL * (front (rotZ imaginary) * center c * front (rotZ quarter)) * back ER := by
  have left : front G * back L * back (zz2 a) = back EL * front G * back L := by
    rw [Matrix.mul_assoc,back_mul,hl,← back_mul,← Matrix.mul_assoc,← back_front]
  have right : back (zz2 b) * (back R * front G) = back R * front G * back ER := by
    rw [← Matrix.mul_assoc,back_mul,hr,← back_mul,Matrix.mul_assoc,back_front,
      ← Matrix.mul_assoc]
  have hm : front G * dual p q * front G =
      front (rotZ imaginary) * center c * front (rotZ quarter) :=
    center_from_pairs c p q hp
  rw [slab,slab,spectator_comm v y b,← Matrix.mul_assoc _ (back (zz2 a)) _,left,
    Matrix.mul_assoc _ (dual v y * back (zz2 b)),Matrix.mul_assoc (dual v y) (back (zz2 b)),right]
  rw [← hm,← hj]
  simp only [Matrix.mul_assoc]

def spectators (g : Native) (i : ℕ) : D := frame (second g i) ⊗ₖ frame (third g i)

theorem local_split (g : Native) (i : ℕ) :
    eval (localLetter g i) = front (spinGate (first g i)) * back (spectators g i) := by
  simp only [localLetter,eval,front_back,spectators,packet_eval]

def rightChunk (g : Native) :=
  word (program g false 2 ++ interactions g false 3)

def middleChunk (g : Native) :=
  word ([localLetter g 3] ++ slice g false 4 ++ slice g false 5)

def leftChunk (g : Native) :=
  word (slice g false 6 ++ slice g false 7 ++ slice g false 8)

theorem chunks (g : Native) :
    execute g = leftChunk g * middleChunk g * rightChunk g := by
  unfold execute leftChunk middleChunk rightChunk
  rw [program,program,program,program,program,program]
  have h : slice g false 3 = interactions g false 3 ++ [localLetter g 3] := rfl
  rw [h]
  simp only [word_append, Matrix.mul_assoc]

theorem center_template (g : Native) :
    middleChunk g =
      (front G * back (spectators g 5)) * slab (g.p12 4) (g.p13 3) (g.p23 4) *
      back (spectators g 4) * slab (g.p12 3) (g.p13 2) (g.p23 3) *
      (back (spectators g 3) * front G) := by
  have h₄ : word (interactions g false 4) = slab (g.p12 3) (g.p13 2) (g.p23 3) :=
    slab_eval (g.p12 3) (g.p13 2) (g.p23 3)
  have h₅ : word (interactions g false 5) = slab (g.p12 4) (g.p13 3) (g.p23 4) :=
    slab_eval (g.p12 4) (g.p13 3) (g.p23 4)
  have hG₃ : spinGate (first g 3) = G := rfl
  have hG₅ : spinGate (first g 5) = G := rfl
  have hI : spinGate (first g 4) = 1 := id_eval
  simp only [middleChunk,slice,word_append,word_one,local_split,h₄,h₅,hG₃,hG₅,
    hI,front_one,Matrix.one_mul,back_front G (spectators g 3),Matrix.mul_assoc]


/-- Local witness data for the two three-layer constructions. The interfaces
Jₗ and Jᵣ split the spectator factors at K5 and K3. The first-wire external
bases UL and UR already include the rotations of the target. -/
structure Assembly (g : Native) (_c : P → ℂ) (UL UR : M)
    (Q0 Q1 Q2 Q3 : D) (p q : Circle) where
  v : P → ℂ
  EL : D
  ER : D
  JL : D
  JR : D
  Lq : M
  Lb : M
  Rq : M
  Rb : M
  v_unit : Fiber.Un (diagonal v)
  l_unit : Fiber.Un EL
  r_unit : Fiber.Un ER
  split5 : spectators g 5 = JL * (Lq ⊗ₖ Lb)
  split3 : spectators g 3 = (Rq ⊗ₖ Rb) * JR
  leftBasis : (Lq ⊗ₖ Lb) * zz2 (g.p23 4) = EL * (Lq ⊗ₖ Lb)
  rightBasis : zz2 (g.p23 3) * (Rq ⊗ₖ Rb) = (Rq ⊗ₖ Rb) * ER
  branch2 : Branch Lq (frame (second g 4)) Rq (g.p12 4) (g.p12 3) p
  branch3 : Branch Lb (frame (third g 4)) Rb (g.p13 3) (g.p13 2) q
  left : leftChunk g * back JL * front (rotZ imaginary) =
      front UL * ctrl (Q0 * diagonal v * ELᴴ) (Q1 * diagonal v * ELᴴ)
  right : front (rotZ quarter) * back JR * rightChunk g =
      ctrl (ERᴴ * (diagonal v)ᴴ * Q2) (ERᴴ * (diagonal v)ᴴ * Q3) * front UR

theorem center_assembly {g : Native} {c : P → ℂ} {UL UR : M} {Q0 Q1 Q2 Q3 : D}
    {p q : Circle} (hp : ∀ k, paired p q k = quarter.val * conj (c k))
    (h : Assembly g c UL UR Q0 Q1 Q2 Q3 p q) :
    middleChunk g = back h.JL * front (rotZ imaginary) * back h.EL *
      center c * back h.ER * front (rotZ quarter) * back h.JR := by
  have eq := center_layers h.leftBasis h.rightBasis (branch_build h.branch2 h.branch3) hp
  rw [center_template,h.split5,h.split3,← back_mul,← back_mul]
  have h₄ : spectators g 4 = frame (second g 4) ⊗ₖ frame (third g 4) := rfl
  rw [h₄,← Matrix.mul_assoc (front G) (back h.JL),← back_front G h.JL,
    Matrix.mul_assoc _ (back h.JR) (front G),back_front G h.JR]
  rw [Matrix.mul_assoc (back h.JL) (front (rotZ imaginary)),
    ← back_front (rotZ imaginary) h.EL,
    Matrix.mul_assoc _ (back h.ER) (front (rotZ quarter)),back_front (rotZ quarter) h.ER]
  calc
    _ = back h.JL * ((front G * back (h.Lq ⊗ₖ h.Lb)) *
          slab (g.p12 4) (g.p13 3) (g.p23 4) *
          back (frame (second g 4) ⊗ₖ frame (third g 4)) *
          slab (g.p12 3) (g.p13 2) (g.p23 3) * (back (h.Rq ⊗ₖ h.Rb) * front G)) *
          back h.JR := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [eq]; simp only [Matrix.mul_assoc]


theorem boundary_cancel (c v : P → ℂ) (EL ER : D)
    (hv : Fiber.Un (diagonal v)) (hl : Fiber.Un EL) (hr : Fiber.Un ER) :
    back (diagonal v * ELᴴ) * back EL * center c * back ER *
      back (ERᴴ * (diagonal v)ᴴ) = center c := by
  have hl' : ELᴴ * EL = 1 := hl
  rw [back_mul,Matrix.mul_assoc (diagonal v),hl',Matrix.mul_one,
    Matrix.mul_assoc _ (back ER),back_mul,← Matrix.mul_assoc ER,hr.right,
    Matrix.one_mul,center_comm,Matrix.mul_assoc,back_mul,hv.right,back_one,Matrix.mul_one]

theorem reconstruct {g : Native} {c : P → ℂ} {UL UR : M} {Q0 Q1 Q2 Q3 : D}
    {p q : Circle} (hp : ∀ k, paired p q k = quarter.val * conj (c k))
    (h : Assembly g c UL UR Q0 Q1 Q2 Q3 p q) :
    decode (normalize g) = front UL * ctrl Q0 Q1 * center c * ctrl Q2 Q3 * front UR := by
  have hL : leftChunk g * back h.JL * front (rotZ imaginary) =
      front UL * ctrl Q0 Q1 * back (diagonal h.v * h.ELᴴ) := by
    rw [h.left,back_ctrl,Matrix.mul_assoc (front UL),ctrl_mul]
    simp only [Matrix.mul_assoc]
  have hR : front (rotZ quarter) * back h.JR * rightChunk g =
      back (h.ERᴴ * (diagonal h.v)ᴴ) * ctrl Q2 Q3 * front UR := by
    rw [h.right,back_ctrl,ctrl_mul]
  rw [← exact_encode,chunks,center_assembly hp h]
  calc
    _ = (leftChunk g * back h.JL * front (rotZ imaginary)) *
        back h.EL * center c * back h.ER *
        (front (rotZ quarter) * back h.JR * rightChunk g) := by simp only [Matrix.mul_assoc]
    _ = front UL * ctrl Q0 Q1 *
        (back (diagonal h.v * h.ELᴴ) * back h.EL * center c * back h.ER *
          back (h.ERᴴ * (diagonal h.v)ᴴ)) * ctrl Q2 Q3 * front UR := by
        rw [hL,hR]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [boundary_cancel c h.v h.EL h.ER h.v_unit h.l_unit h.r_unit]

/-- The right perturbations may move the four-dimensional right block.
No convergence assumption on a selected tuple of layer angles is involved. -/
theorem exact_of_right_limit {c : P → ℂ} {UL UR : M} {Q0 Q1 Q2 Q3 : D}
    {p q : Circle} (hp : ∀ k, paired p q k = quarter.val * conj (c k))
    (A : ℕ → D) (ha : Filter.Tendsto A Filter.atTop (nhds Q2))
    (g : ℕ → Native) (h : ∀ n, Assembly (g n) c UL UR Q0 Q1 (A n) Q3 p q) :
    ∃ x : QIS63, decode x = front UL * ctrl Q0 Q1 * center c * ctrl Q2 Q3 * front UR := by
  let f := fun W => front UL * ctrl Q0 Q1 * center c * ctrl W Q3 * front UR
  have hc : Continuous (fun W => ctrl W Q3) := by
    apply continuous_matrix
    intro i j
    simp only [ctrl,Matrix.add_apply,kroneckerMap_apply]
    exact (continuous_const.mul (continuous_id.matrix_elem _ _)).add continuous_const
  have hf : Continuous f := (continuous_const.matrix_mul hc).matrix_mul continuous_const
  apply compact_image.isClosed.mem_of_tendsto ((hf.tendsto Q2).comp ha)
  exact Filter.Eventually.of_forall fun n => ⟨normalize (g n),reconstruct hp (h n)⟩


/-! Construction of both branches of (9.15), including a vanishing entry
in the upper row. The two basis changes have the same azimuth. -/
def basis (ξ r : Circle) : M := rotZ ξ * frame (rotY r)

theorem z_adjoint (p : Circle) : (rotZ p)ᴴ = rotZ (flip p) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ,diagonal_apply,flip,pick,Complex.star_def]

theorem z_unit (p : Circle) : Fiber.Un (rotZ p) := by
  rw [Fiber.Un,z_adjoint,rotZ_inverse]

theorem frame_unit (q : Full) : Fiber.Un (frame q) := by
  have h := spinGate_su (packet q)
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff',star_eq_conjTranspose,packet_eval] at h
  exact h.1

theorem basis_unit (ξ r : Circle) : Fiber.Un (basis ξ r) :=
  (z_unit ξ).mul (frame_unit (rotY r))

theorem strip_basis (ξ r s p : Circle) :
    (basis ξ r)ᴴ * rotZ p * basis ξ s =
    (frame (rotY r))ᴴ * rotZ p * frame (rotY s) := by
  have hc : rotZ p * rotZ ξ = rotZ ξ * rotZ p := by
    have hm : times p ξ = times ξ p := Subtype.ext (mul_comm _ _)
    rw [rotZ_mul,rotZ_mul,hm]
  rw [basis,basis,conjTranspose_mul,Matrix.mul_assoc _ (rotZ p),
    ← Matrix.mul_assoc (rotZ p),hc,Matrix.mul_assoc (rotZ ξ),← Matrix.mul_assoc _ (rotZ ξ),
    Matrix.mul_assoc _ (rotZ ξ)ᴴ,z_adjoint,rotZ_inverse,Matrix.mul_one,
    ← Matrix.mul_assoc]

def rowA (r s p : Circle) : ℂ :=
  r.val.re*p.val*s.val.re + r.val.im*conj p.val*s.val.im
def rowB (r s p : Circle) : ℂ :=
  r.val.re*p.val*s.val.im - r.val.im*conj p.val*s.val.re

theorem basis_row (ξ r s p : Circle) :
    (basis ξ r)ᴴ * rotZ p * basis ξ s = spin (rowA r s p) (rowB r s p) := by
  rw [strip_basis]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,frame,rotY,rotZ,pick,Matrix.mul_apply,Fin.sum_univ_two,
      diagonal_apply,rowA,rowB,Complex.star_def] <;> ring

theorem row_norm {a b : ℂ} (h : Fiber.Un (spin a b)) :
    ‖a‖^2 + ‖b‖^2 = 1 := by
  have hh := congrArg (fun X : M => X 0 0) h.right
  simp [Matrix.mul_apply,Fin.sum_univ_two,spin,Complex.star_def] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,Complex.ofReal_one]
  simpa only [mul_comm (conj a),mul_comm (conj b)] using hh

theorem axis_phases (x y : Circle) :
    ∃ u v : Circle, u.val * v.val = x.val ∧ u.val * conj v.val = y.val := by
  let z := times x y
  let t := z.val.arg / 2
  let u : Circle := ⟨Complex.exp ((t:ℂ)*Complex.I),Complex.norm_exp_ofReal_mul_I t⟩
  have hu : u.val * u.val = x.val * y.val := by
    have hz := Complex.norm_mul_exp_arg_mul_I z.val
    rw [z.property,Complex.ofReal_one,one_mul] at hz
    change Complex.exp ((t:ℂ)*Complex.I) * Complex.exp ((t:ℂ)*Complex.I) = z.val
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,show t+t=z.val.arg by unfold t;ring,hz]
  refine ⟨u,times (flip u) x,?_,?_⟩
  · change u.val * (conj u.val * x.val) = x.val
    rw [← mul_assoc,mul_comm u.val,conj_unit,one_mul]
  · change u.val * conj (conj u.val * x.val) = y.val
    rw [map_mul,starRingEnd_self_apply,← mul_assoc,hu,mul_comm x.val,mul_assoc,
      mul_comm x.val,conj_unit,mul_one]

theorem real_sandwich {u v k : Circle} {a b : ℂ}
    (ha : u.val * v.val * (k.val.re:ℂ) = a)
    (hb : u.val * conj v.val * (k.val.im:ℂ) = b) :
    rotZ u * frame (rotY k) * rotZ v = spin a b := by
  rw [← ha,← hb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,frame,rotY,rotZ,pick,mul_diagonal,diagonal_mul,Complex.star_def] <;> ring

theorem euler_pair {a b : ℂ} (h : Fiber.Un (spin a b)) :
    ∃ u k v : Circle, rotZ u * frame (rotY k) * rotZ v = spin a b ∧
       rotZ (flip u) * frame (rotY k) * rotZ (flip v) = spin (conj a) (conj b) := by
  obtain ⟨u,v,hu,hv⟩ := axis_phases (argument a) (argument b)
  let k : Circle := ⟨⟨‖a‖,‖b‖⟩,by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
    simpa only [pow_two] using row_norm h⟩
  have ha : u.val * v.val * (k.val.re:ℂ) = a := by rw [hu]; exact recover_argument a
  have hb : u.val * conj v.val * (k.val.im:ℂ) = b := by rw [hv]; exact recover_argument b
  refine ⟨u,k,v,real_sandwich ha hb,real_sandwich ?_ ?_⟩
  · simpa only [flip,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) ha
  · simpa only [flip,map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) hb


theorem branch_exists (ξ r s p : Circle) :
    ∃ u k v : Circle, Branch (basis ξ r) (frame (rotY k)) (basis ξ s)ᴴ u v p := by
  have h : Fiber.Un (spin (rowA r s p) (rowB r s p)) := by
    rw [← basis_row ξ]
    exact ((basis_unit ξ r).adj.mul (z_unit p)).mul (basis_unit ξ s)
  obtain ⟨u,k,v,ha,hb⟩ := euler_pair h
  have erase (X t : M) (hx : X = (basis ξ r)ᴴ * t * basis ξ s) :
      basis ξ r * X * (basis ξ s)ᴴ = t := by
    have hs : basis ξ s * (basis ξ s)ᴴ = 1 := (basis_unit ξ s).right
    rw [hx,← Matrix.mul_assoc,← Matrix.mul_assoc,(basis_unit ξ r).right,
      Matrix.one_mul,Matrix.mul_assoc,hs,Matrix.mul_one]
  refine ⟨u,k,v,⟨?_,?_⟩⟩
  · have eq : rotZ u * frame (rotY k) * rotZ v = (basis ξ r)ᴴ * rotZ p * basis ξ s :=
      ha.trans (basis_row ξ r s p).symm
    simpa only [Matrix.mul_assoc] using erase _ _ eq
  · have eq : rotZ (flip u) * frame (rotY k) * rotZ (flip v) =
        (basis ξ r)ᴴ * rotZ (flip p) * basis ξ s := by
      rw [hb,basis_row]
      simp [rowA,rowB,flip]
    simpa only [Matrix.mul_assoc] using erase _ _ eq


/-- Insert the central layers while preserving the two outer triples. -/
def install (g : Native) (u k v x d y : Circle) : Native :=
  {g with
    v2 := fun i => if i=4 then rotY k else g.v2 i
    v3 := fun i => if i=4 then rotY d else g.v3 i
    p12 := fun i => if i=3 then v else if i=4 then u else g.p12 i
    p13 := fun i => if i=2 then y else if i=3 then x else g.p13 i}

theorem install_left (g : Native) (u k v x d y : Circle) :
    leftChunk (install g u k v x d y) = leftChunk g := by
  unfold leftChunk
  apply congrArg word
  rfl

theorem install_right (g : Native) (u k v x d y : Circle) :
    rightChunk (install g u k v x d y) = rightChunk g := by
  unfold rightChunk
  apply congrArg word
  rfl


/-- Outer triples with coplanar spectator axes, before central synthesis. -/
structure Triples (g : Native) (UL UR : M)
    (Q0 Q1 Q2 Q3 : D) where
  v : P → ℂ
  EL : D
  ER : D
  JL : D
  JR : D
  ξ : Circle
  η : Circle
  r : Circle
  s : Circle
  t : Circle
  w : Circle
  v_unit : Fiber.Un (diagonal v)
  l_unit : Fiber.Un EL
  r_unit : Fiber.Un ER
  split5 : spectators g 5 = JL * (basis ξ r ⊗ₖ basis η t)
  split3 : spectators g 3 = ((basis ξ s)ᴴ ⊗ₖ (basis η w)ᴴ) * JR
  leftBasis : (basis ξ r ⊗ₖ basis η t) * zz2 (g.p23 4) = EL * (basis ξ r ⊗ₖ basis η t)
  rightBasis : zz2 (g.p23 3) * ((basis ξ s)ᴴ ⊗ₖ (basis η w)ᴴ) = ((basis ξ s)ᴴ ⊗ₖ (basis η w)ᴴ) * ER
  left : leftChunk g * back JL * front (rotZ imaginary) =
      front UL * ctrl (Q0 * diagonal v * ELᴴ) (Q1 * diagonal v * ELᴴ)
  right : front (rotZ quarter) * back JR * rightChunk g =
      ctrl (ERᴴ * (diagonal v)ᴴ * Q2) (ERᴴ * (diagonal v)ᴴ * Q3) * front UR


theorem insert_middle {g : Native} {UL UR : M} {Q0 Q1 Q2 Q3 : D}
    (h : Triples g UL UR Q0 Q1 Q2 Q3) (c : P → ℂ) (p q : Circle) :
    ∃ u k v x d y : Circle, Nonempty (Assembly (install g u k v x d y) c
      UL UR Q0 Q1 Q2 Q3 p q) := by
  obtain ⟨u,k,v,hq⟩ := branch_exists h.ξ h.r h.s p
  obtain ⟨x,d,y,hb⟩ := branch_exists h.η h.t h.w q
  refine ⟨u,k,v,x,d,y,⟨{
    v := h.v
    EL := h.EL
    ER := h.ER
    JL := h.JL
    JR := h.JR
    Lq := basis h.ξ h.r
    Rq := (basis h.ξ h.s)ᴴ
    Lb := basis h.η h.t
    Rb := (basis h.η h.w)ᴴ
    v_unit := h.v_unit
    l_unit := h.l_unit
    r_unit := h.r_unit
    split5 := h.split5
    split3 := h.split3
    leftBasis := h.leftBasis
    rightBasis := h.rightBasis
    branch2 := hq
    branch3 := hb
    left := ?_
    right := ?_
  }⟩⟩
  · rw [install_left]; exact h.left
  · rw [install_right]; exact h.right

theorem from_triples {g : Native} {c : P → ℂ} {UL UR : M} {Q0 Q1 Q2 Q3 : D}
    {p q : Circle} (hp : ∀ k, paired p q k = quarter.val * conj (c k))
    (h : Triples g UL UR Q0 Q1 Q2 Q3) :
    ∃ x : QIS63, decode x = front UL * ctrl Q0 Q1 * center c * ctrl Q2 Q3 * front UR := by
  obtain ⟨_,_,_,_,_,_,⟨hw⟩⟩ := insert_middle h c p q
  exact ⟨_,reconstruct hp hw⟩

theorem from_perturbed_triples {c : P → ℂ} {UL UR : M} {Q0 Q1 Q2 Q3 : D}
    {p q : Circle} (hp : ∀ k, paired p q k = quarter.val * conj (c k))
    (A : ℕ → D) (ha : Filter.Tendsto A Filter.atTop (nhds Q2))
    (hs : ∀ n, ∃ g : Native, Nonempty (Triples g UL UR Q0 Q1 (A n) Q3)) :
    ∃ x : QIS63, decode x = front UL * ctrl Q0 Q1 * center c * ctrl Q2 Q3 * front UR := by
  have h : ∀ n, ∃ g : Native, Nonempty (Assembly g c UL UR Q0 Q1 (A n) Q3 p q) := by
    intro n
    obtain ⟨_,⟨ht⟩⟩ := hs n
    obtain ⟨_,_,_,_,_,_,hw⟩ := insert_middle ht c p q
    exact ⟨_,hw⟩
  choose g hg using h
  exact exact_of_right_limit hp A ha g fun n => Classical.choice (hg n)

end SU8.Reconstruct

