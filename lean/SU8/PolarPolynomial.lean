import SU8.Weight
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Appendix C.2. Work with integral multiples of the displayed
expressions. The common factor 1010 = 2·505 is one modulo 1009.
The variable ρ here is scaled by 1010² relative to the Gram matrix. -/
open Matrix SU8.Radical
noncomputable section
namespace SU8.PolarPolynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Family (R : Type) := Fin 3 → M 4 R

variable {R S : Type} [CommRing R] [CommRing S]

def half (R : Type) [CommRing R] : R := 505
def scale (R : Type) [CommRing R] : R := 1010

theorem scale_eq : scale R = 2 * half R := by unfold scale half; norm_num

structure Blocks (R : Type) where
  a : M 4 R
  b : M 4 R
  c : M 4 R
  d : M 4 R

structure Split (R : Type) where
  h₀ : M 4 R
  h₁ : M 4 R
  k₀ : M 4 R
  k₁ : M 4 R

def split (z : R) (o : Blocks R) : Split R where
  h₀ := scale R • (o.b+o.c) + (half R*z) • (o.d-o.a)
  h₁ := half R • (o.d+o.a)
  k₀ := scale R • (o.d-o.a) - (half R*z) • (o.b+o.c)
  k₁ := half R • (o.c-o.b)

def square (z : R) := z^2 + 4

def cubic (W : R) (H J : M 4 R) :=
  (H*(H*H)).trace + 3*W*(H*(J*J)).trace

def gram₀ (W : R) (A B : M 4 R) := A*A-W • (B*B)
def gram₁ (A B : M 4 R) := A*B-B*A

def sumPair (D : M 4 R) : R := half R * scale R * D.trace
def productPair (W : R) (D E : M 4 R) : R :=
  half R ^ 3 * scale R * D.trace ^ 2 -
  (half R * scale R)^2 * ((D*D).trace+W*(E*E).trace)

def disc (s q : R) : R := s^2-4*q

/-- Coefficients of K(sI-D) after reduction by w²-W. -/
def polar₀ (W s : R) (A B D E : M 4 R) :=
  s • A - scale R ^ 2 • (A*D+W • (B*E))
def polar₁ (s : R) (A B D E : M 4 R) :=
  s • B - scale R ^ 2 • (A*E+B*D)

/-- The two exterior basis families are E and its coefficientwise
conjugate. They are supplied separately to keep i a formal variable. -/
def wedge (U V : Family R) (A B : M 4 R) : M 3 R :=
  fun i j => half R ^ 2 * ((V j)ᵀ * Aᵀ * U i * B).trace

def score (X Y : M 3 R) :=
  let D := Y*X-X*Y
  (D+Dᵀ).det

def reduced (W : R) (U V : Family R) (A B : M 4 R) :=
  score (wedge U V A A + W • wedge U V B B)
    (wedge U V A B + wedge U V B A)

def family (φ : R →+* S) (U : Family R) : Family S := fun i => φ.mapMatrix (U i)
def affine (q : R) (A B : M 4 R) : M 4 (Pair q) :=
  (base q).mapMatrix A + root q • (base q).mapMatrix B

def marker (W q : R) (U V : Family R) (A B L J : M 4 R) : Pair q :=
  reduced (base q W) (family (base q) U) (family (base q) V)
    (affine q L A) (affine q J B)

structure Terms (R : Type) where
  b : R
  q : R
  d : R
  p₀ : R
  p₁ : R

def terms (W : R) (U V : Family R) (o : Split R) : Terms R :=
  let D := gram₀ W o.k₀ o.k₁
  let E := gram₁ o.k₀ o.k₁
  let s := sumPair D
  let q := productPair W D E
  let L := polar₀ W s o.k₀ o.k₁ D E
  let J := polar₁ s o.k₀ o.k₁ D E
  let p := marker W q U V o.k₀ o.k₁ L J
  ⟨cubic W o.h₀ o.h₁,q,disc s q,p.a,p.b⟩

def Blocks.map (o : Blocks R) (φ : R →+* S) : Blocks S :=
  ⟨φ.mapMatrix o.a,φ.mapMatrix o.b,φ.mapMatrix o.c,φ.mapMatrix o.d⟩
def Split.map (o : Split R) (φ : R →+* S) : Split S :=
  ⟨φ.mapMatrix o.h₀,φ.mapMatrix o.h₁,φ.mapMatrix o.k₀,φ.mapMatrix o.k₁⟩
def Terms.map (o : Terms R) (φ : R →+* S) : Terms S :=
  ⟨φ o.b,φ o.q,φ o.d,φ o.p₀,φ o.p₁⟩

end SU8.PolarPolynomial
