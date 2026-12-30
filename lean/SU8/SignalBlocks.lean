import SU8.SignalMirror

/-! The unnormalised observable is traceless and has scalar square.
The linear equation on the input plane makes the first rotated
diagonal block traceless as well. -/
open Matrix SU8.PolarPolynomial SU8.TransferK
noncomputable section
namespace SU8.SpinChart
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

variable {R T : Type} [CommRing R] [CommRing T] {V Vc : M 8 R} {g₀ : R}

structure Reciprocal (V Vc : M 8 R) (g₀ : R) : Prop where
  left : (blocks Vc)ᵀ * blocks V = g₀ • (1:Full R)
  right : blocks V * (blocks Vc)ᵀ = g₀ • (1:Full R)

theorem Reciprocal.map (h : Reciprocal V Vc g₀) (φ : R →+* T) :
    Reciprocal (φ.mapMatrix V) (φ.mapMatrix Vc) (φ g₀) := by
  have a := congrArg φ.mapMatrix h.left
  have b := congrArg φ.mapMatrix h.right
  have s (r : R) (A : Full R) : φ.mapMatrix (r • A) = φ r • φ.mapMatrix A := by
    ext i j;exact map_mul φ r (A i j)
  rw [map_mul,s,map_one] at a b
  exact ⟨a,b⟩

theorem gate_mul (a b c d e f g h : R) :
    gate a b c d * gate e f g h = gate (a*e+b*g) (a*f+b*h) (c*e+d*g) (c*f+d*h) := by
  simp only [gate,fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,one_mul,
    smul_smul,add_smul,mul_comm]

theorem gate_scalar (a : R) : gate a 0 0 a = a • (1 : Full R) := by
  rw [← fromBlocks_one,fromBlocks_smul,gate,zero_smul,smul_zero]

theorem gate_transpose (a b c d : R) : (gate a b c d)ᵀ = gate a c b d := by
  simp only [gate,fromBlocks_transpose,transpose_smul,transpose_one]

theorem tilt_sq {i : R} (hi : i^2 = -1) (x : Vec R) :
    tilt i x * tilt i x = normSq x • (1:Full R) := by
  rw [tilt,gate_mul,← gate_scalar,normSq,Fin.sum_univ_three]
  ring_nf
  rw [hi]
  ring_nf

theorem trace_blocks (A B C D : M 4 R) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  rw [trace,Fintype.sum_sum_type]
  rfl

theorem tilt_tr (i : R) (x : Vec R) : (tilt i x).trace = 0 := by
  rw [tilt,gate,trace_blocks,neg_smul,trace_neg,add_neg_cancel]

theorem Reciprocal.obs_sq (h : Reciprocal V Vc g₀) {i : R} (hi : i^2 = -1) (x : Vec R) :
    join (obs i V Vc x) * join (obs i V Vc x) = (g₀^2*normSq x) • (1:Full R) := by
  rw [join_obs,Matrix.mul_assoc,← Matrix.mul_assoc _ (_ * _) _,← Matrix.mul_assoc _ _ (tilt i x),
    h.left,smul_mul_assoc,one_mul,smul_mul_assoc,mul_smul_comm,
    Matrix.mul_assoc (blocks V),← Matrix.mul_assoc (tilt i x),tilt_sq hi,
    smul_mul_assoc,one_mul,mul_smul_comm,h.right,smul_smul,smul_smul]
  congr 1;ring

theorem Reciprocal.obs_tr (h : Reciprocal V Vc g₀) (i : R) (x : Vec R) :
    (obs i V Vc x).a.trace + (obs i V Vc x).d.trace = 0 := by
  have e : (join (obs i V Vc x)).trace = 0 := by
    rw [join_obs,trace_mul_comm,← Matrix.mul_assoc,h.left,smul_mul_assoc,one_mul,
      trace_smul,tilt_tr,smul_zero]
  rwa [join,trace_blocks] at e

theorem direction_plane (X Z : Vec R) (z a : R) :
    ∑ j, direction X Z z a j * (2*X j-z*Z j) = 0 := by
  simp [Fin.sum_univ_three,direction,pole,tangent]
  ring

theorem plane_trace [IsDomain R] [CharZero R] (O : Signals R) (z a : R) :
    (split z (combine O (direction (tx O) (tz O) z a))).h₀.trace = 0 := by
  let x := direction (tx O) (tz O) z a
  have k : half R ^ 2 ≠ 0 := by norm_num [half]
  apply mul_left_cancel₀ k
  rw [mul_zero,← direction_plane (tx O) (tz O) z a]
  change half R^2 * (split z (combine O x)).h₀.trace =
    ∑ j, x j * (2*tx O j-z*tz O j)
  simp only [split,combine,scale_eq,trace_add,trace_smul,trace_sub,trace_sum,
    smul_eq_mul,tx,tz,Fin.sum_univ_three]
  ring

end SU8.SpinChart
