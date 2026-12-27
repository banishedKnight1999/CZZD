import SU8.Rotation
import SU8.Zero
import SU8.CSD
import SU8.Reconstruct

/-! # From compatible CSD to the two fixed middle gates
All objects are expressed in the computational order of the three wires.
We solve the two phase equations on the circle itself, including the two
endpoints and degenerate singular spectra. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation
open SU8.Word SU8.Reconstruct
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.CenterBridge

def idx : P ≃ Fin 4 := finProdFinEquiv

def pairGate (X : M4) : D := X.submatrix idx idx

theorem pair_un {X : M4} (hu : Un X) : Un (pairGate X) := by
  rw [Un,pairGate,conjTranspose_submatrix,submatrix_mul_equiv,show Xᴴ*X=1 from hu,
    submatrix_one_equiv]

theorem diag_ctrl (A B : M4) :
    toGate (diag2 A B) = ctrl (pairGate A) (pairGate B) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases i <;> fin_cases j <;>
    simp [toGate,wireIso,diag2,ctrl,pzero,pone,kroneckerMap_apply,pairGate,idx]

theorem local_front (q : SpinData) : localWord q = front (spinGate q) := by
  rw [localWord,eval,idle_eq,one_kronecker_one]
  rfl

def cis (t : ℝ) : ℂ := (Real.cos t:ℂ) + (Real.sin t:ℂ)*Complex.I
def phasesOf (u : Angles) (k : P) : ℂ := cis (Ang u (idx k))

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by
  have h : ‖cis t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,cis,Complex.normSq_add_mul_I,Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (cis t)]

theorem complementary (a b : ℝ) (h : a+b = Real.pi/2) :
    cis b = Complex.I * conj (cis a) := by
  rw [show b = Real.pi/2 - a by linarith,cis,cis,Real.cos_pi_div_two_sub,Real.sin_pi_div_two_sub]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  linear_combination (Real.sin a:ℂ)*Complex.I_sq

theorem core_center (u : Angles) :
    toGate (core (cc u) (ss u)) = center (phasesOf u) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  fin_cases i <;> fin_cases j <;> by_cases h : p=q <;>
    simp [toGate,wireIso,core,cc,ss,diagonal_apply,center,sectors,realSpin,phasesOf,cis,idx,h]


/-- Square-root choice works even if one of the two targets equals −1. -/
theorem two_phases (a b : Circle) :
    ∃ p q : Circle, p.val*q.val = a.val ∧ p.val*conj q.val = b.val := by
  obtain ⟨p,hp⟩ := circle_root (times a b)
  change p.val*p.val = a.val*b.val at hp
  refine ⟨p,times (flip p) a, ?_, ?_⟩
  · change p.val*(conj p.val*a.val) = a.val
    rw [← mul_assoc,mul_comm p.val,conj_unit,one_mul]
  · change p.val*conj (conj p.val*a.val) = b.val
    rw [map_mul,starRingEnd_self_apply,← mul_assoc,hp,mul_comm a.val,mul_assoc,
      mul_comm a.val,conj_unit,mul_one]

theorem solve_pairs (v : P → ℂ) (hv : ∀ k, ‖v k‖=1)
    (h0 : v (1,1) = conj (v (0,0))) (h1 : v (1,0) = conj (v (0,1))) :
    ∃ p q : Circle, ∀ k, paired p q k = v k := by
  obtain ⟨p,q,ha,hb⟩ := two_phases ⟨v (0,0),hv _⟩ ⟨v (0,1),hv _⟩
  change p.val * q.val = v (0,0) at ha
  change p.val * conj q.val = v (0,1) at hb
  refine ⟨p,q,?_⟩
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [paired,branch,pick,Complex.star_def]
  · exact ha
  · exact hb
  · rw [h1,← hb,map_mul,starRingEnd_self_apply]
  · exact (map_mul (conj : ℂ →+* ℂ) p.val q.val).symm.trans
      ((congrArg (fun z : ℂ => conj z) ha).trans h0.symm)

theorem complementary_quarter (a b : ℝ) (h : a+b = Real.pi/2) :
    quarter.val * conj (cis b) = conj (quarter.val * conj (cis a)) := by
  rw [complementary a b h,map_mul,map_mul,starRingEnd_self_apply,Complex.conj_I,
    ← mul_assoc,mul_comm quarter.val,quarter_conj]

theorem balanced_pairs (u : Angles) (h0 : u.a+u.d = Real.pi/2)
    (h1 : u.b+u.c = Real.pi/2) :
    ∃ p q : Circle, ∀ k, paired p q k = quarter.val * conj (phasesOf u k) := by
  apply solve_pairs (fun k => quarter.val * conj (phasesOf u k))
  · intro k
    simp [norm_mul,quarter.property,phasesOf,norm_cis]
  · exact complementary_quarter u.a u.d h0
  · exact complementary_quarter u.b u.c h1


theorem rotZ_cancel (z : Circle) : rotZ z * rotZ (flip z) = 1 := by
  have eq : times z (flip z) = oneC := Subtype.ext ((mul_comm _ _).trans (conj_unit z))
  rw [rotZ_mul,eq,rotZ_one]

def middle (p q : Circle) : Gate :=
  front (rotZ (flip imaginary)) *
    (front G * ctrl (rotZ p ⊗ₖ rotZ q) (rotZ (flip p) ⊗ₖ rotZ (flip q)) * front G) *
    front (rotZ (flip quarter))

theorem middle_exact {c : P → ℂ} {p q : Circle}
    (hp : ∀ k, paired p q k = quarter.val * conj (c k)) :
    middle p q = center c := by
  rw [middle,center_from_pairs _ _ _ hp,← Matrix.mul_assoc,← Matrix.mul_assoc,front_mul,
    rotZ_inverse,front_one,Matrix.one_mul,Matrix.mul_assoc,front_mul,rotZ_cancel,
    front_one,Matrix.mul_one]

/-- These coordinates keep a single joint witness for the two exterior
matrices, the complementary angles and the two interacting phases. -/
structure Reduction (U : Gate) (E : Triple) where
  l : SpinData
  r : SpinData
  u : Angles
  A : M4
  B : M4
  R : M4
  S : M4
  p : Circle
  q : Circle
  ha : Un A
  hb : Un B
  hr : Un R
  hs : Un S
  ad : u.a+u.d = Real.pi/2
  bc : u.b+u.c = Real.pi/2
  zero : F E (B * Aᴴ) = 0
  pairs : ∀ k, paired p q k = quarter.val * conj (phasesOf u k)
  eq : U = front (spinGate l) * ctrl (pairGate A) (pairGate B) * center (phasesOf u) *
    ctrl (pairGate R) (pairGate S) * front (spinGate r)

/-- Unconditional reduction for every special unitary target on three wires. -/
theorem reduce (U : Gate) (hu : U ∈ SU T) (E : Triple) : Nonempty (Reduction U E) := by
  obtain ⟨l,r,u,A,B,R,S,ha,hb,hr,hs,hf,had,hbc,hz⟩ :=
    compatible_wires SU8.Zero.zero_principle SU8.CSD.exists_csd U hu E
  obtain ⟨p,q,hp⟩ := balanced_pairs u had hbc
  rw [diag_ctrl,diag_ctrl,core_center,local_front,local_front] at hf
  exact ⟨⟨l,r,u,A,B,R,S,p,q,ha,hb,hr,hs,had,hbc,hz,hp,hf⟩⟩

theorem Reduction.matrix {U : Gate} {E : Triple} (s : Reduction U E) :
    U = front (spinGate s.l) * ctrl (pairGate s.A) (pairGate s.B) * middle s.p s.q *
      ctrl (pairGate s.R) (pairGate s.S) * front (spinGate s.r) := by
  rw [middle_exact s.pairs]
  exact s.eq


def zPacket (z : Circle) : SpinData :=
  ⟨z.val.re,0,0,z.val.im,by
    simpa using (show z.val.re^2 + z.val.im^2 = 1 by
      rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm,z.property,one_pow])⟩

theorem zPacket_eval (z : Circle) : spinGate (zPacket z) = rotZ z := by
  have hz : (z.val.re : ℂ) + z.val.im*Complex.I = z.val := Complex.re_add_im _
  simp only [spinGate,quat,zPacket,hz,Complex.ofReal_zero,zero_mul,zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ,pick,SU8.Word.spin,diagonal_apply]

def onFirst (q : SpinData) : Letter := .locals q idle idle

theorem onFirst_eval (q : SpinData) : eval (onFirst q) = front (spinGate q) := local_front q

/-- Chronological program of the isolated center. The two diagonal
interactions have independent unit-circle parameters. -/
def programCenter (p q : Circle) : List Letter :=
  [onFirst (zPacket (flip quarter)),onFirst spinG,edge e12 p,edge e13 q,
   onFirst spinG,onFirst (zPacket (flip imaginary))]

theorem center_program_formula (p q : Circle) :
    word (programCenter p q) = front (rotZ (flip imaginary)) *
      (front G * (eval (edge e13 q) * eval (edge e12 p)) * front G) *
      front (rotZ (flip quarter)) := by
  simp only [programCenter,word,Matrix.one_mul,onFirst_eval,zPacket_eval,G,Matrix.mul_assoc]


theorem center_program (p q : Circle) : word (programCenter p q) = middle p q := by
  rw [center_program_formula,dual_eval]
  rfl

theorem Reduction.explicit {U : Gate} {E : Triple} (s : Reduction U E) :
    U = front (spinGate s.l) * ctrl (pairGate s.A) (pairGate s.B) *
      word (programCenter s.p s.q) * ctrl (pairGate s.R) (pairGate s.S) * front (spinGate s.r) := by
  rw [center_program]
  exact s.matrix

/-- Exact reconstruction given the two boundary syntheses and the middle
basis changes with the ties specified by this same reduction. -/
theorem Reduction.decode_eq {U : Gate} {E : Triple} (s : Reduction U E) {g : Native}
    (a : Assembly g (phasesOf s.u) (spinGate s.l) (spinGate s.r)
      (pairGate s.A) (pairGate s.B) (pairGate s.R) (pairGate s.S) s.p s.q) :
    decode (SU8.Reconstruct.normalize g) = U :=
  (SU8.Reconstruct.reconstruct s.pairs a).trans s.eq.symm

theorem Reduction.decode_limit {U : Gate} {E : Triple} (s : Reduction U E)
    (Y : ℕ → D) (hy : Filter.Tendsto Y Filter.atTop (nhds (pairGate s.R)))
    (g : ℕ → Native) (a : ∀ n, Assembly (g n) (phasesOf s.u) (spinGate s.l) (spinGate s.r)
      (pairGate s.A) (pairGate s.B) (Y n) (pairGate s.S) s.p s.q) :
    ∃ x : QIS63, decode x = U := by
  obtain ⟨x,h⟩ := exact_of_right_limit s.pairs Y hy g a
  exact ⟨x,h.trans s.eq.symm⟩


/-- An independent QIS63 program for the isolated central matrix. The last
programmable 12 edge cancels the fixed quarter phase in the native chart.
The conversion to the compensated chart is then exactly the general one. -/
def isolated (p q : Circle) : Native where
  in1 := advance (rotY oneC) (flip quarter)
  mid3 := rotY oneC
  out2 := rotY oneC
  out3 := rotY oneC
  v2 := fun _ => rotY oneC
  v3 := fun _ => rotY oneC
  outY := oneC
  outZ := flip imaginary
  y6 := oneC
  y7 := oneC
  p12 := ![oneC,oneC,oneC,p,oneC,flip quarter]
  p13 := ![oneC,oneC,q,oneC,oneC,oneC,oneC]
  p23 := fun _ => oneC

theorem one_frame : frame (rotY oneC) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frame,rotY,oneC,SU8.Word.spin,Matrix.one_apply]

theorem one_edge (e : T ≃ T) : eval (edge e oneC) = 1 := by
  rw [edge_diag]
  simp [oneC,diagonal_one]

theorem cancel_edge (e : T ≃ T) (z : Circle) :
    eval (edge e (flip z)) * eval (edge e z) = 1 := by
  rw [edge_diag,edge_diag,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg diagonal
  funext i
  by_cases h : (e i).1 = (e i).2.1
  · simpa only [SU8.Reconstruct.flip,h,if_true] using conj_unit z
  · simpa only [SU8.Reconstruct.flip,h,if_false,starRingEnd_self_apply] using
      (show z.val * conj z.val = 1 from (mul_comm _ _).trans (conj_unit z))

theorem isolated_locals (p q : Circle) (i : ℕ) (hi : i ≤ 8) :
    eval (localLetter (isolated p q) i) =
      if i=0 then front (rotZ (flip quarter)) else if i=8 then front (rotZ (flip imaginary))
      else if i=3 ∨ i=5 then front G else 1 := by
  have hs : spectators (isolated p q) i = 1 := by
    have h₂ : second (isolated p q) i = rotY oneC := by
      rw [second,wire]
      split
      · rfl
      · rw [if_pos (by omega)]
        rfl
    have h₃ : third (isolated p q) i = rotY oneC := by
      rw [third,wire]
      split
      · rfl
      · split
        · rfl
        · split_ifs <;> rfl
    rw [spectators,h₂,h₃,one_frame,one_kronecker_one]
  rw [local_split,hs,back_one,Matrix.mul_one,first]
  split_ifs
  · rw [packet_eval]
    change front (frame (advance (rotY oneC) (flip quarter))) = _
    rw [← advance_eq,one_frame,Matrix.one_mul]
  · rw [packet_eval]
    change front (frame (advance (rotY oneC) (flip imaginary))) = _
    rw [← advance_eq,one_frame,Matrix.one_mul]
  · rfl
  · rw [id_eval,front_one]


theorem isolated_left (p q : Circle) :
    leftChunk (isolated p q) = front (rotZ (flip imaginary)) := by
  change word [edge e12 quarter,edge e13 oneC,edge e23 oneC,localLetter (isolated p q) 6,
    edge e13 oneC,edge e23 oneC,localLetter (isolated p q) 7,
    edge e12 (flip quarter),edge e13 oneC,edge e23 oneC,localLetter (isolated p q) 8] = _
  simp only [word,one_edge,Matrix.one_mul,Matrix.mul_one,isolated_locals p q 6 (by decide),
    isolated_locals p q 7 (by decide),isolated_locals p q 8 (by decide)]
  simp [Matrix.mul_assoc,cancel_edge]

theorem isolated_right (p q : Circle) :
    rightChunk (isolated p q) = front (rotZ (flip quarter)) := by
  change word [localLetter (isolated p q) 0,
    edge e12 oneC,edge e13 oneC,edge e23 oneC,localLetter (isolated p q) 1,
    edge e12 oneC,edge e13 oneC,edge e23 oneC,localLetter (isolated p q) 2,
    edge e12 oneC,edge e23 oneC] = _
  simp only [word,one_edge,Matrix.one_mul,Matrix.mul_one,isolated_locals p q 0 (by decide),
    isolated_locals p q 1 (by decide),isolated_locals p q 2 (by decide)]
  simp

theorem isolated_middle (p q : Circle) :
    middleChunk (isolated p q) = front G * dual p q * front G := by
  change word [localLetter (isolated p q) 3,
    edge e12 p,edge e13 q,edge e23 oneC,localLetter (isolated p q) 4,
    edge e12 oneC,edge e13 oneC,edge e23 oneC,localLetter (isolated p q) 5] = _
  simp only [word,one_edge,Matrix.one_mul,Matrix.mul_one,isolated_locals p q 3 (by decide),
    isolated_locals p q 4 (by decide),isolated_locals p q 5 (by decide)]
  simp [Matrix.mul_assoc,← dual_eval]

def centralCode (p q : Circle) : QIS63 := SU8.Reconstruct.normalize (isolated p q)

theorem central_decode (p q : Circle) : decode (centralCode p q) = middle p q := by
  rw [centralCode,← exact_encode,chunks,isolated_left,isolated_right,isolated_middle]
  rfl

theorem Reduction.center_decode {U : Gate} {E : Triple} (s : Reduction U E) :
    decode (centralCode s.p s.q) = center (phasesOf s.u) := by
  rw [central_decode,middle_exact s.pairs]

theorem Reduction.normalized {U : Gate} {E : Triple} (s : Reduction U E) :
    U = front (spinGate s.l) * ctrl (pairGate s.A) (pairGate s.B) *
      decode (centralCode s.p s.q) * ctrl (pairGate s.R) (pairGate s.S) * front (spinGate s.r) := by
  rw [s.center_decode]
  exact s.eq


/-- All universal quantifiers range over actual three-qubit gate matrices. -/
theorem global_center (U : Gate) (hu : U ∈ SU T) (E : Triple) :
    ∃ (l r : SpinData) (u : Angles) (A B R S : M4) (p q : Circle),
      Un A ∧ Un B ∧ Un R ∧ Un S ∧
      u.a+u.d = Real.pi/2 ∧ u.b+u.c = Real.pi/2 ∧ F E (B*Aᴴ) = 0 ∧
      (∀ k, paired p q k = quarter.val * conj (phasesOf u k)) ∧
      decode (centralCode p q) = toGate (core (cc u) (ss u)) ∧
      U = front (spinGate l) * ctrl (pairGate A) (pairGate B) *
        decode (centralCode p q) * ctrl (pairGate R) (pairGate S) * front (spinGate r) := by
  obtain ⟨s⟩ := reduce U hu E
  exact ⟨s.l,s.r,s.u,s.A,s.B,s.R,s.S,s.p,s.q,s.ha,s.hb,s.hr,s.hs,s.ad,s.bc,s.zero,
    s.pairs,s.center_decode.trans (core_center s.u).symm,s.normalized⟩

/-- Combine the unmodified left and right triples with two pairs of
spectator frames. The middle free phases can be filled independently. -/
def stitch (l r : Native) (x₅ y₅ x₃ y₃ : Full) (a b : Circle) : Native where
  in1 := r.in1
  mid3 := y₅
  out2 := l.out2
  out3 := l.out3
  v2 := ![r.v2 0,r.v2 1,r.v2 2,x₃,rotY oneC,x₅,l.v2 6,l.v2 7]
  v3 := ![r.v3 0,r.v3 1,r.v3 2,y₃,rotY oneC]
  outY := l.outY
  outZ := l.outZ
  y6 := l.y6
  y7 := l.y7
  p12 := ![r.p12 0,r.p12 1,r.p12 2,oneC,oneC,l.p12 5]
  p13 := ![r.p13 0,r.p13 1,oneC,oneC,l.p13 4,l.p13 5,l.p13 6]
  p23 := ![r.p23 0,r.p23 1,r.p23 2,b,a,l.p23 5,l.p23 6,l.p23 7]

theorem stitch_left (l r : Native) (x y s t : Full) (a b : Circle) :
    leftChunk (stitch l r x y s t a b) = leftChunk l := by
  rfl

theorem stitch_right (l r : Native) (x y s t : Full) (a b : Circle) :
    rightChunk (stitch l r x y s t a b) = rightChunk r := by
  rfl


theorem tensor_adj (A B : M) : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext i j
  simp only [conjTranspose_apply,kroneckerMap_apply,StarMul.star_mul]
  rw [mul_comm]

theorem tensor_unit {A B : M} (ha : Un A) (hb : Un B) : Un (A ⊗ₖ B) := by
  rw [Un,tensor_adj,← mul_kronecker_mul,show Aᴴ*A=1 from ha,show Bᴴ*B=1 from hb,
    one_kronecker_one]

theorem diagonal_unit {v : P → ℂ} (hv : ∀ i, ‖v i‖ = 1) : Un (diagonal v) := by
  rw [Un,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg diagonal
  funext i
  exact conj_unit ⟨v i,hv i⟩

theorem zz2_unit (z : Circle) : Un (zz2 z) := by
  apply diagonal_unit
  intro i
  split <;> simp [z.property]

theorem full_adj (x : Full) : ∃ y : Full, frame y = (frame x)ᴴ := by
  refine ⟨⟨(conj x.val.1,-x.val.2),by simpa using x.property⟩,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,SU8.Word.spin,Complex.star_def]

theorem full_mul (x y : Full) : ∃ z : Full, frame z = frame x * frame y := by
  let a := x.val.1 * y.val.1 - x.val.2 * conj y.val.2
  let b := x.val.1 * y.val.2 + x.val.2 * conj y.val.1
  have he : SU8.Word.spin a b = frame x * frame y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frame,SU8.Word.spin,a,b,Complex.star_def,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have h : Un (SU8.Word.spin a b) := he.symm ▸ (frame_unit x).mul (frame_unit y)
  have hu := row_norm h
  rw [Complex.sq_norm,Complex.sq_norm] at hu
  exact ⟨⟨(a,b),hu⟩,he⟩

theorem full_basis (ξ r : Circle) : ∃ x : Full, frame x = basis ξ r := by
  have h : frame (advance (rotY oneC) ξ) = rotZ ξ := by
    rw [← advance_eq,one_frame,Matrix.one_mul]
  rw [basis,← h]
  exact full_mul _ _

def twoBasis (ξ η r t : Circle) : D := basis ξ r ⊗ₖ basis η t

def twist (ξ η r t a : Circle) : D :=
  twoBasis ξ η r t * zz2 a * (twoBasis ξ η r t)ᴴ

theorem twoBasis_unit (ξ η r t : Circle) : Un (twoBasis ξ η r t) :=
  tensor_unit (basis_unit ξ r) (basis_unit η t)

theorem twist_unit (ξ η r t a : Circle) : Un (twist ξ η r t a) :=
  ((twoBasis_unit ξ η r t).mul (zz2_unit a)).mul (twoBasis_unit ξ η r t).adj

theorem twist_left (ξ η r t a : Circle) :
    twoBasis ξ η r t * zz2 a = twist ξ η r t a * twoBasis ξ η r t := by
  have h := twoBasis_unit ξ η r t
  unfold Un at h
  rw [twist,Matrix.mul_assoc,h,Matrix.mul_one]

theorem twist_right (ξ η r t a : Circle) :
    zz2 a * ((basis ξ r)ᴴ ⊗ₖ (basis η t)ᴴ) =
      ((basis ξ r)ᴴ ⊗ₖ (basis η t)ᴴ) * twist ξ η r t a := by
  rw [← tensor_adj]
  change zz2 a * (twoBasis ξ η r t)ᴴ = (twoBasis ξ η r t)ᴴ * _
  have h := twoBasis_unit ξ η r t
  unfold Un at h
  rw [twist,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul]


def localPair (x y : Full) : D := frame x ⊗ₖ frame y

theorem absorb_left (x y : Full) (ξ η r t : Circle) :
    ∃ l m : Full, localPair l m = localPair x y * twoBasis ξ η r t := by
  obtain ⟨u,hu⟩ := full_basis ξ r
  obtain ⟨v,hv⟩ := full_basis η t
  obtain ⟨l,hl⟩ := full_mul x u
  obtain ⟨m,hm⟩ := full_mul y v
  exact ⟨l,m,by rw [localPair,hl,hm,hu,hv,localPair,twoBasis,mul_kronecker_mul]⟩

theorem absorb_right (x y : Full) (ξ η s w : Circle) :
    ∃ l m : Full, localPair l m = ((basis ξ s)ᴴ ⊗ₖ (basis η w)ᴴ) * localPair x y := by
  obtain ⟨u,hu⟩ := full_basis ξ s
  obtain ⟨v,hv⟩ := full_basis η w
  obtain ⟨u',hu'⟩ := full_adj u
  obtain ⟨v',hv'⟩ := full_adj v
  obtain ⟨l,hl⟩ := full_mul u' x
  obtain ⟨m,hm⟩ := full_mul v' y
  exact ⟨l,m,by rw [localPair,hl,hm,hu',hv',hu,hv,localPair,mul_kronecker_mul]⟩

/-- The two outside syntheses may use separate parameter tables. Their
interface consists of one common diagonal and two common azimuths. -/
structure Boundaries (UL UR : M) (Q0 Q1 Q2 Q3 : D) where
  leftTable : Native
  rightTable : Native
  v : P → ℂ
  unit : ∀ i, ‖v i‖ = 1
  ξ : Circle
  η : Circle
  r : Circle
  s : Circle
  t : Circle
  w : Circle
  a : Circle
  b : Circle
  xl : Full
  yl : Full
  xr : Full
  yr : Full
  left : leftChunk leftTable * back (localPair xl yl) * front (rotZ imaginary) =
      front UL * ctrl (Q0 * diagonal v * (twist ξ η r t a)ᴴ)
        (Q1 * diagonal v * (twist ξ η r t a)ᴴ)
  right : front (rotZ quarter) * back (localPair xr yr) * rightChunk rightTable =
      ctrl ((twist ξ η s w b)ᴴ * (diagonal v)ᴴ * Q2)
        ((twist ξ η s w b)ᴴ * (diagonal v)ᴴ * Q3) * front UR

/-- No conditions are imposed on the entries of the outside tables at
layers four and five. The proof fills them while preserving both triples. -/
theorem Boundaries.combine {UL UR : M} {Q0 Q1 Q2 Q3 : D}
    (h : Boundaries UL UR Q0 Q1 Q2 Q3) :
    ∃ g : Native, Nonempty (Triples g UL UR Q0 Q1 Q2 Q3) := by
  obtain ⟨x,y,hl⟩ := absorb_left h.xl h.yl h.ξ h.η h.r h.t
  obtain ⟨u,v,hr⟩ := absorb_right h.xr h.yr h.ξ h.η h.s h.w
  refine ⟨stitch h.leftTable h.rightTable x y u v h.a h.b,⟨⟨h.v,
    twist h.ξ h.η h.r h.t h.a,twist h.ξ h.η h.s h.w h.b,
    localPair h.xl h.yl,localPair h.xr h.yr,h.ξ,h.η,h.r,h.s,h.t,h.w,
    diagonal_unit h.unit,twist_unit _ _ _ _ _,twist_unit _ _ _ _ _,hl,hr,
    twist_left h.ξ h.η h.r h.t h.a,twist_right h.ξ h.η h.s h.w h.b,?_,?_⟩⟩⟩
  · rw [stitch_left]
    exact h.left
  · rw [stitch_right]
    exact h.right

theorem Reduction.from_boundaries {U : Gate} {E : Triple} (s : Reduction U E)
    (h : Boundaries (spinGate s.l) (spinGate s.r)
      (pairGate s.A) (pairGate s.B) (pairGate s.R) (pairGate s.S)) :
    ∃ x : QIS63, decode x = U := by
  obtain ⟨g,⟨ht⟩⟩ := h.combine
  obtain ⟨x,hx⟩ := from_triples s.pairs ht
  exact ⟨x,hx.trans s.eq.symm⟩

theorem Reduction.from_boundary_limit {U : Gate} {E : Triple} (s : Reduction U E)
    (Y : ℕ → D) (hy : Filter.Tendsto Y Filter.atTop (nhds (pairGate s.R)))
    (h : ∀ n, Nonempty (Boundaries (spinGate s.l) (spinGate s.r)
      (pairGate s.A) (pairGate s.B) (Y n) (pairGate s.S))) :
    ∃ x : QIS63, decode x = U := by
  obtain ⟨x,hx⟩ := from_perturbed_triples s.pairs Y hy (fun n => (Classical.choice (h n)).combine)
  exact ⟨x,hx.trans s.eq.symm⟩


theorem real_output (w : Circle) :
    toGate (roll w)ᴴ = front (frame (rotY (flip w))) := by
  have he : roll w = SU8.Rotation.spin w.val.re (-(w.val.im:ℂ)) := by
    simp [roll,SU8.Rotation.spin]
  rw [he,spin_adj,spin_tensor]
  simp [front,frame,rotY,SU8.Reconstruct.flip]

def unpack (q : SpinData) : Full :=
  ⟨((q.w:ℂ)+q.z*Complex.I,(q.y:ℂ)+q.x*Complex.I),by
    rw [Complex.normSq_add_mul_I,Complex.normSq_add_mul_I]
    linarith [q.unit]⟩

theorem unpack_eval (q : SpinData) : frame (unpack q) = spinGate q := rfl

/-- A stronger interface for the boundary synthesis. The left exterior
rotation can be kept real and the right exterior rotation has full SU(2)
data. No polar-angle search on these two gates is needed. -/
theorem reduce_real (U : Gate) (hu : U ∈ SU T) (E : Triple) :
    ∃ (s : Reduction U E) (w : Circle) (v : Full),
      spinGate s.l = frame (rotY w) ∧ spinGate s.r = frame v := by
  obtain ⟨x,w,u,A,B,R,S,ha,hb,hr,hs,hf,had,hbc,hz⟩ :=
    compatible_original SU8.Zero.zero_principle SU8.CSD.exists_csd
      (toBlocks8 U) (toBlocks8_un hu) E
  obtain ⟨r,hr'⟩ := input_word x
  obtain ⟨p,q,hp⟩ := balanced_pairs u had hbc
  let l := packet (rotY (flip w))
  have h : U = front (spinGate l) * ctrl (pairGate A) (pairGate B) * center (phasesOf u) *
      ctrl (pairGate R) (pairGate S) * front (spinGate r) := by
    simpa only [toGate_blocks8,toGate_mul,real_output,hr',local_front,l,packet_eval,
      core_center,diag_ctrl,Matrix.mul_assoc] using congrArg toGate hf
  exact ⟨⟨l,r,u,A,B,R,S,p,q,ha,hb,hr,hs,had,hbc,hz,hp,h⟩,
    flip w,unpack r,packet_eval _,rfl⟩


set_option maxRecDepth 8000

theorem det_link {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} {b : ℂ} (h : A = B) (hb : B.det = b) : A.det = b :=
  (congrArg det h).trans hb

theorem det_ctrl_general {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (X : Matrix n n ℂ) (A B : Matrix m m ℂ) (e : n ≃ (m ⊕ m))
    (h : X = (fromBlocks A 0 0 B).submatrix e e) : X.det = A.det * B.det := by
  rw [h,det_submatrix_equiv_self,det_fromBlocks_zero₂₁]

theorem det_ctrl (A B : M4) :
    (ctrl (pairGate A) (pairGate B)).det = A.det * B.det :=
  det_ctrl_general (ctrl (pairGate A) (pairGate B)) A B wireIso (diag_ctrl A B).symm

theorem det_front (q : SpinData) : (front (spinGate q)).det = 1 :=
  det_link (onFirst_eval q).symm (mem_specialUnitaryGroup_iff.mp (letter_su (onFirst q))).2

theorem five_det {n : Type} [Fintype n] [DecidableEq n]
    {X A B C D E : Matrix n n ℂ} (he : X = A*B*C*D*E)
    {b d : ℂ} (ha : A.det = 1) (hb : B.det = b) (hc : C.det = 1)
    (hd : D.det = d) (hf : E.det = 1) (hx : X.det = 1) : b*d = 1 := by
  rw [he,det_mul,det_mul,det_mul,det_mul,ha,hb,hc,hd,hf,one_mul,mul_one,mul_one] at hx
  exact hx

theorem Reduction.determinants {U : Gate} {E : Triple} (s : Reduction U E)
    (hu : U ∈ SU T) : s.A.det * s.B.det * (s.R.det * s.S.det) = 1 :=
  five_det s.normalized (det_front s.l) (det_ctrl s.A s.B)
    (decode_special (centralCode s.p s.q)).2 (det_ctrl s.R s.S) (det_front s.r)
    (mem_specialUnitaryGroup_iff.mp hu).2

/-- The remaining two exterior identities are stated on four unitary
matrices. The sequence only moves the first right block. -/
def OutsideCover (E : Triple) : Prop :=
  ∀ (A B R S : M4), Un A → Un B → Un R → Un S →
    A.det*B.det*(R.det*S.det) = 1 → F E (B*Aᴴ) = 0 →
    ∀ (w : Circle) (v : Full), ∃ Y : ℕ → D,
      Filter.Tendsto Y Filter.atTop (nhds (pairGate R)) ∧
      ∀ n, Nonempty (Boundaries (frame (rotY w)) (frame v)
        (pairGate A) (pairGate B) (Y n) (pairGate S))

theorem coverage_of_outside {E : Triple} (h : OutsideCover E)
    (U : Gate) (hu : U ∈ SU T) : ∃ x : QIS63, decode x = U := by
  obtain ⟨s,w,v,hl,hr⟩ := reduce_real U hu E
  obtain ⟨Y,hy,hY⟩ := h s.A s.B s.R s.S s.ha s.hb s.hr s.hs (s.determinants hu) s.zero w v
  apply s.from_boundary_limit Y hy
  rw [hl,hr]
  exact hY

end SU8.CenterBridge
