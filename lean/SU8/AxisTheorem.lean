import SU8.Zero
import SU8.Rotation
import SU8.CSD
import Mathlib.Data.Matrix.Notation
/-! Theorem 1.1 for a great circle given by any unit normal n.
All tensor products in the marker use the order 00,01,10,11. -/
open Matrix SU8.Fiber SU8.Marker SU8.Selection SU8.Global SU8.Rotation
open scoped ComplexConjugate
noncomputable section
namespace SU8.AxisTheorem

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def pauli : Fin 3 → M2 :=
  ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]

def tensor (A B : M2) : M4 := fun i j =>
  A ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i).1 ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm j).1 *
  B ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i).2 ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm j).2

def generators : Triple := fun j =>
  Complex.I • (tensor (pauli 1) (pauli 1) * tensor 1 (pauli j))

theorem xz (U : M8) (hu : Un U) (E : Triple) :
    ∃ (x : S2) (w : S1) (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = (roll w)ᴴ * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame x)ᴴ ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧ F E (B * Aᴴ) = 0 :=
  compatible_original Zero.zero_principle CSD.exists_csd U hu E

def Frame (V : M8) : Prop := Un V ∧ ∃ a b, V = spin a b

theorem input_frame (x : S2) : Frame (inFrame x) :=
  ⟨(input_ok x).1, _, _, rfl⟩

theorem frame_adj {V : M8} (h : Frame V) : Frame Vᴴ := by
  obtain ⟨hu,a,b,rfl⟩ := h
  refine ⟨hu.adj,conj a,-b,?_⟩
  simp only [spin,local_adj,map_neg,starRingEnd_self_apply,neg_neg]

theorem frame_mul {U V : M8} (h : Frame U) (g : Frame V) : Frame (U*V) := by
  obtain ⟨hu,a,b,rfl⟩ := h
  obtain ⟨hv,c,d,rfl⟩ := g
  refine ⟨hu.mul hv,a*c-conj b*d,b*c+conj a*d,?_⟩
  simp only [spin,local_mul,map_add,map_sub,map_mul,starRingEnd_self_apply]
  apply local_congr <;> ring

theorem frame_axis {V : M8} (h : Frame V) : ∃ x, obs V = bloch x := by
  obtain ⟨hu,a,b,rfl⟩ := h
  have hs : conj a * a + conj b * b = 1 := by
    rw [Un,spin,local_adj,local_mul] at hu
    simpa [localGate] using congrArg (fun m : M8 => m (.inl 0) (.inl 0)) hu
  rw [spin_axis]
  let z := 2*b*conj a
  have hz : z.re^2 + z.im^2 = 4 * Complex.normSq b * Complex.normSq a := by
    rw [sq,sq,← Complex.normSq_apply]
    simp [z,Complex.normSq_mul,mul_assoc]; ring
  have hh : Complex.normSq a + Complex.normSq b = 1 := by
    rw [mul_comm (conj a),mul_comm (conj b),Complex.mul_conj,Complex.mul_conj] at hs
    exact_mod_cast hs
  let x : S2 := ⟨![z.re,z.im, Complex.normSq a - Complex.normSq b],by
    simp [Fin.sum_univ_succ]
    nlinarith [congrArg (fun t : ℝ => t ^ 2) hh]⟩
  have hx : transverse x = z := by simp [transverse,x]
  refine ⟨x,?_⟩
  rw [bloch,hx]
  simp [x,z,Complex.mul_conj,map_ofNat]
  apply local_congr <;> ring


def alongY : S2 := ⟨![0,1,0], by simp [Fin.sum_univ_succ]⟩

def turn (n : S2) := inFrame n * (inFrame alongY)ᴴ

theorem turn_frame (n : S2) : Frame (turn n) :=
  frame_mul (input_frame n) (frame_adj (input_frame alongY))

theorem turn_normal (n : S2) : turn n * bloch alongY * (turn n)ᴴ = bloch n := by
  have h := (input_ok alongY).1
  rw [← (input_ok alongY).2,← (input_ok n).2,turn,obs,obs,conjTranspose_mul,
      conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (inFrame alongY)ᴴ (inFrame alongY),show _ = _ from h,Matrix.one_mul]
  rw [← Matrix.mul_assoc (inFrame alongY)ᴴ (inFrame alongY),show _ = _ from h,Matrix.one_mul]

theorem roll_frame (w : S1) : Frame (roll w) := by
  refine ⟨roll_unit w,w.val.re,-(w.val.im:ℂ),?_⟩
  simp [roll,spin]

theorem alongY_anti (w : S1) :
    bloch alongY * obs (roll w)ᴴ = - (obs (roll w)ᴴ * bloch alongY) := by
  have hy : bloch alongY = localGate 0 (-Complex.I) Complex.I 0 := by
    simp [bloch,transverse,alongY]
  rw [hy,obs,conjTranspose_conjTranspose,roll,local_adj,local_Z,local_mul,local_mul,
    local_mul,local_mul,local_neg]
  simp only [map_neg,Complex.conj_ofReal]
  apply local_congr <;> ring

theorem anti_transfer {U : M8} (hu : Un U) {X Y : M8} (h : X*Y = -(Y*X)) :
    U*X*Uᴴ * (U*Y*Uᴴ) = -(U*Y*Uᴴ * (U*X*Uᴴ)) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,← Matrix.mul_assoc Uᴴ U,show _ = _ from hu,Matrix.one_mul,
    Matrix.one_mul,← Matrix.mul_assoc X, h, Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

def dot (n y : S2) := ∑ i, n.val i * y.val i

theorem anti_orthogonal (n y : S2)
    (h : bloch n * bloch y = -(bloch y * bloch n)) : dot n y = 0 := by
  rw [bloch,bloch,local_mul,local_mul,local_neg] at h
  have k := congrArg (fun m : M8 => (m (.inl 0) (.inl 0)).re) h
  simp [localGate,transverse,Complex.mul_re,Complex.mul_im] at k
  simp [dot,Fin.sum_univ_succ]
  linarith

theorem turn_circle (n : S2) (w : S1) :
    ∃ y, obs (turn n * (roll w)ᴴ) = bloch y ∧ dot n y = 0 := by
  obtain ⟨y,hy⟩ := frame_axis (frame_mul (turn_frame n) (frame_adj (roll_frame w)))
  refine ⟨y,hy,anti_orthogonal n y ?_⟩
  have hm : obs (turn n * (roll w)ᴴ) = turn n * obs (roll w)ᴴ * (turn n)ᴴ := by
    simp only [obs,conjTranspose_mul,Matrix.mul_assoc]
  have hh := anti_transfer (turn_frame n).1 (alongY_anti w)
  rw [turn_normal] at hh
  rw [← hy,hm]
  exact hh


/-- Manuscript Theorem 1.1 for any unit normal of the output circle.
The relative phase is retained. -/
theorem compatible_axes (U : M8) (hu : Un U) (n : S2) :
    ∃ (x y : S2) (L R : M8) (u : Angles) (A B P Q : M4),
      Frame L ∧ Frame R ∧ obs L = bloch y ∧ obs R = bloch x ∧ dot n y = 0 ∧
      Un A ∧ Un B ∧ Un P ∧ Un Q ∧
      U = L * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * Rᴴ ∧
      u.a + u.d = Real.pi/2 ∧ u.b + u.c = Real.pi/2 ∧
      F generators (B * Aᴴ) = 0 := by
  obtain ⟨x,w,u,A,B,P,Q,ha,hb,hp,hq,hf,hm,hn,hz⟩ :=
    xz ((turn n)ᴴ*U) ((turn_frame n).1.adj.mul hu) generators
  obtain ⟨y,hy,hd⟩ := turn_circle n w
  refine ⟨x,y,_,_,u,A,B,P,Q,frame_mul (turn_frame n) (frame_adj (roll_frame w)),
    input_frame x,hy,(input_ok x).2,hd,ha,hb,hp,hq,?_,hm,hn,hz⟩
  have he := congrArg (turn n * ·) hf
  dsimp only at he
  rw [← Matrix.mul_assoc,(turn_frame n).1.right,Matrix.one_mul] at he
  simpa only [Matrix.mul_assoc] using he

end SU8.AxisTheorem
