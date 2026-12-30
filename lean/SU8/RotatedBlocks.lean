import SU8.ScaledGram
import SU8.SignalBlocks

/-! The rational half-angle chart. The two reciprocal chart
parameters give an invertible change of basis whenever ω is a unit
at the chosen point. The square identity needs no cancellation. -/
open Matrix SU8.PolarPolynomial SU8.SpinChart SU8.ScaledGram
noncomputable section
namespace SU8.RotatedBlocks
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {R : Type} [CommRing R] {z ω t u : R}

structure Chart (z ω t u : R) : Prop where
  sum : ω = t+u
  diff : z = t-u
  inv : t*u = 1

theorem chart {r : R} (hr : r*2 = 1) (h : ω^2 = square z) :
    Chart z ω (r*(ω+z)) (r*(ω-z)) := by
  constructor
  · linear_combination -ω*hr
  · linear_combination -z*hr
  · rw [square] at h
    linear_combination r^2*h + (r*2+1)*hr

def first (t : R) := gate 1 t (-t) 1
def lastGate (u : R) := gate u (-1) 1 u

theorem Chart.gates (h : Chart z ω t u) :
    first t * lastGate u = ω • (1:Full R) ∧ lastGate u * first t = ω • (1:Full R) := by
  simp only [first,lastGate,gate_mul,← gate_scalar,one_mul,mul_one,mul_neg,neg_mul,neg_neg,
    h.inv,mul_comm u t,neg_add_cancel,add_neg_cancel,h.sum,add_comm u t,neg_one_mul,and_self]

def rotated (ω : R) (d : Split R) : Full R :=
  fromBlocks (component ω d.h₀ d.h₁) (component (-ω) d.k₀ d.k₁)
    (component ω d.k₀ d.k₁) (component ω (-d.h₀) d.h₁)

theorem Chart.rotate (h : Chart z ω t u) (o : Blocks R) :
    rotated ω (split z o) = scale R^2 • (first t * SpinChart.join o * lastGate u) := by
  have ht : u*t = 1 := by rw [mul_comm,h.inv]
  simp only [rotated,component,split,first,lastGate,gate,SpinChart.join,fromBlocks_multiply,
    smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,fromBlocks_smul,
    Matrix.mul_neg,Matrix.neg_mul,one_smul,neg_smul,smul_add,smul_neg,smul_smul,ht]
  rw [h.sum,h.diff,scale_eq]
  rw [fromBlocks_inj]
  refine ⟨?_,?_,?_,?_⟩ <;> module

theorem Chart.rotated_sq (h : Chart z ω t u) {o : Blocks R} {m : R}
    (he : SpinChart.join o * SpinChart.join o = m • (1:Full R)) :
    rotated ω (split z o) * rotated ω (split z o) =
      (scale R^4*ω^2*m) • (1:Full R) := by
  rw [h.rotate,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc,
    ← Matrix.mul_assoc (lastGate u) (_ * _) _,← Matrix.mul_assoc (lastGate u) (first t) _,
    h.gates.2,smul_mul_assoc,one_mul,smul_mul_assoc,mul_smul_comm,
    Matrix.mul_assoc (first t),← Matrix.mul_assoc (SpinChart.join o),he,smul_mul_assoc,one_mul,
    mul_smul_comm,h.gates.1]
  module

end SU8.RotatedBlocks
