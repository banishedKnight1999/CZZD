import SU8.CubicTrace
import SU8.RotatedBlocks

/-! On each input line satisfying the cubic, both products of
the off-diagonal blocks obey the same quadratic identity. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart SU8.ScaledGram SU8.QuadraticFour
noncomputable section
namespace SU8.RotatedBlocks
set_option maxHeartbeats 1600000
set_option maxRecDepth 10500

variable {R : Type} [CommRing R] {z ω m g t u W : R} {V Vc : M 8 R} {d : Split R}

def front (d : Split R) (ω : R) := component ω d.h₀ d.h₁
def back (d : Split R) (ω : R) := component ω (-d.h₀) d.h₁
def lower (d : Split R) (ω : R) := component ω d.k₀ d.k₁
def total (d : Split R) (W : R) := sumPair (gram₀ W d.k₀ d.k₁)
def pair (d : Split R) (W : R) :=
  productPair W (gram₀ W d.k₀ d.k₁) (gram₁ d.k₀ d.k₁)

def axis (O : Signals R) (z a : R) := direction (tx O) (tz O) z a
def parts (O : Signals R) (z a : R) := split z (combine O (axis O z a))

structure Balanced (d : Split R) (W ω m : R) : Prop where
  root : ω^2 = W
  law : SquareLaw (front d ω) (lower d (-ω)) (lower d ω) (back d ω) m
  zero : (front d ω).trace = 0 ∧ (back d ω).trace = 0
  cubics : (front d ω * (front d ω * front d ω)).trace = 0 ∧
    (back d ω * (back d ω * back d ω)).trace = 0

variable [IsDomain R] [CharZero R]

theorem balanced (hw : ω^2 = W) (hc : cubic W d.h₀ d.h₁ = 0)
    (h₀ : d.h₀.trace = 0) (h₁ : d.h₁.trace = 0)
    (hs : rotated ω d * rotated ω d = m • (1:Full R)) : Balanced d W ω m := by
  have h : SquareLaw (front d ω) (lower d (-ω)) (lower d ω) (back d ω) m :=
    square_law hs
  have ht : (front d ω).trace = 0 ∧ (back d ω).trace = 0 := by
    simp [front,back,component,h₀,h₁]
  refine ⟨hw,h,ht,h.vanish ht.1 ht.2 ?_⟩
  exact (cubic_diff hw d.h₀ d.h₁).trans (by rw [hc,mul_zero])

theorem Balanced.laws (h : Balanced d W ω m) :
    Law (lower d (-ω)*lower d ω) (total d W) (pair d W) ∧
    Law (lower d ω*lower d (-ω)) (total d W) (pair d W) := by
  have e := gram_traces d.k₀ d.k₁ h.root
  have f := reverse_traces d.k₀ d.k₁ h.root
  exact ⟨derive h.law.left h.zero.1 h.cubics.1 e.1 e.2,
    derive h.law.right h.zero.2 h.cubics.2 f.1 f.2⟩

theorem of_line {i a : R} (hi : i^2 = -1) (h : Reciprocal V Vc g)
    (ht : Chart z ω t u) (hw : ω^2 = square z)
    (hc : (system z a i (signals i V Vc)).b = 0) :
    Balanced (parts (signals i V Vc) z a) (square z) ω
      (scale R^4*ω^2*(g^2*normSq (axis (signals i V Vc) z a))) := by
  let x := axis (signals i V Vc) z a
  apply balanced hw hc (plane_trace _ _ _)
  · change (split z (combine (signals i V Vc) x)).h₁.trace = 0
    rw [combine_obs,split]
    dsimp only
    rw [trace_smul,add_comm,trace_add,h.obs_tr,smul_zero]
  · rw [combine_obs]
    exact ht.rotated_sq (h.obs_sq hi x)

end SU8.RotatedBlocks
