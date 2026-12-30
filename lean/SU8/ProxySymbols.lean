import SU8.ProxyResidue
import SU8.GaussianPoly

/-! Clear the proxy denominator with a common positive multiple
whose residue is one. Both characters therefore give the original
anchor matrices, independently of the rounding precision. -/
open Matrix SU8.ProxyProgram SU8.ProxyResidue SU8.PolarPolynomial SU8.SpinChart
open SU8.FixedProxy SU8.GaussianPoly SU8.Residue
noncomputable section
namespace SU8.ProxySymbols
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

abbrev A := BitCost.Symbols Index
variable {R S : Type} [CommRing R] [CommRing S]

def matrix (f : Index → R) (s : Bool) : M 8 (GaussianPoly.G R) := fun i j =>
  let a := f (some (i,j,false))
  let b := f (some (i,j,true))
  let k := f none ^ 1007
  ⟨k*a,k*(if s then -b else b)⟩

def raw (f : Index → R) : Signals (GaussianPoly.G R) :=
  signals (imag R) (matrix f false) (matrix f true)

def vars : Index → A := MvPolynomial.X

def sample (φ : R →+* S) (i : S) (f : Index → R) : M 8 S := fun a b =>
  φ (f none)^1007 * (φ (f (some (a,b,false)))+i*φ (f (some (a,b,true))))

theorem read_pos (φ : R →+* S) (i : S) (hi : i^2 = -1) (f : Index → R) :
    (character φ i hi).mapMatrix (matrix f false) = sample φ i f := by
  ext a b
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,char_val,matrix,sample,
    Bool.false_eq_true,if_false,map_pow,map_mul]
  ring

theorem read_neg (φ : R →+* S) (i : S) (hi : i^2 = -1) (f : Index → R) :
    (character φ i hi).mapMatrix (matrix f true) = sample φ (-i) f := by
  ext a b
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,char_val,matrix,sample,
    if_true,map_pow,map_mul,map_neg]
  ring

theorem read (φ : R →+* S) (i : S) (hi : i^2 = -1) (f : Index → R) :
    change (character φ i hi) (raw f) = signals i (sample φ i f) (sample φ (-i) f) := by
  rw [raw,signals_map,read_pos,read_neg,char_imag]

theorem post {T : Type} [CommRing T] (φ : R →+* S) (ψ : S →+* T) (i : S) (f : Index → R) :
    sample (ψ.comp φ) (ψ i) f = ψ.mapMatrix (sample φ i f) := by
  ext a b
  simp [sample]

theorem fermat {d : K} (h : d ≠ 0) : d^1008 = 1 := by
  apply mul_right_cancel₀ h
  rw [one_mul,← pow_succ]
  exact ZMod.pow_card d

theorem split {d : K} (h : d ≠ 0) (x y : K) :
    d^1007 * (d*((x+y)/2)+469*(d*((x-y)/(2*469)))) = x ∧
    d^1007 * (d*((x+y)/2)+(-469)*(d*((x-y)/(2*469)))) = y := by
  have s : (469:K) ≠ 0 := by decide
  have t : (2:K) ≠ 0 := by decide
  have a : (x+y)/2+469*((x-y)/(2*469)) = x := by field_simp;ring
  have b : (x+y)/2+(-469)*((x-y)/(2*469)) = y := by field_simp;ring
  rw [mul_left_comm (469:K),mul_left_comm (-469:K),← mul_add,← mul_add,a,b,
    ← mul_assoc,← mul_assoc,← pow_succ,fermat h,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

theorem anchor {d : K} (h : d ≠ 0) :
    sample (atResidue d) 469 vars = X₀ ∧ sample (atResidue d) (-469) vars = Y₀ := by
  have t (j : Index) : atResidue d (vars j) = line d j :=
    MvPolynomial.eval₂Hom_X' _ _ _
  constructor
  · ext i j
    simp only [sample,t,line]
    exact (split h _ _).1
  · ext i j
    simp only [sample,t,line]
    exact (split h _ _).2

theorem positive {d : K} (h : d ≠ 0) (a : (469:K)^2 = -1) :
    change (character (atResidue d) 469 a) (raw vars) = signals 469 X₀ Y₀ := by
  rw [read,(anchor h).1,(anchor h).2]

theorem negative {d : K} (h : d ≠ 0) (a : (-469:K)^2 = -1) :
    change (character (atResidue d) (-469) a) (raw vars) = signals (-469) Y₀ X₀ := by
  rw [read,neg_neg,(anchor h).1,(anchor h).2]

end SU8.ProxySymbols
