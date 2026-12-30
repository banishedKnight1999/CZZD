import SU8.PolarChange
import SU8.TransferK
import Mathlib.Data.Matrix.Notation

/-! Appendix C.2, equations for the transfer plane. Use a pair
(V,Vc) to distinguish coefficientwise conjugation from conjugating
the slope at which a polynomial is evaluated. -/
open Matrix SU8.PolarPolynomial SU8.TransferK
noncomputable section
namespace SU8.SpinChart
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

abbrev Vec (R : Type) := Fin 3 → R
abbrev Full (R : Type) := Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) R
abbrev Signals (R : Type) := Fin 3 → Blocks R

variable {R S : Type} [CommRing R] [CommRing S]

def pauli (i : R) : Fin 3 → M 2 R :=
  ![!![0,1;1,0], !![0,-i;i,0], !![1,0;0,-1]]

def tensor (A B : M 2 R) : M 4 R := fun i j =>
  A ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i).1
    ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm j).1 *
  B ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm i).2
    ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm j).2

def generators (i : R) : Family R := fun j =>
  i • (tensor (pauli i 1) (pauli i 1) * tensor 1 (pauli i j))

def gate (a b c d : R) : Full R :=
  fromBlocks (a • (1:M 4 R)) (b • (1:M 4 R)) (c • (1:M 4 R)) (d • (1:M 4 R))

def tilt (i : R) (x : Vec R) := gate (x 2) (x 0-x 1*i) (x 0+x 1*i) (-x 2)

def extract (A : Full R) : Blocks R :=
  ⟨A.toBlocks₁₁,A.toBlocks₁₂,A.toBlocks₂₁,A.toBlocks₂₂⟩

def obs (i : R) (V Vc : M 8 R) (x : Vec R) :=
  extract (blocks V * tilt i x * (blocks Vc)ᵀ)

def signals (i : R) (V Vc : M 8 R) : Signals R :=
  fun j => obs i V Vc (Pi.single j 1)

def tx (O : Signals R) : Vec R := fun j =>
  half R ^ 3 * ((O j).b+(O j).c).trace
def tz (O : Signals R) : Vec R := fun j =>
  half R ^ 3 * ((O j).a-(O j).d).trace

def pole (X Z : Vec R) : Vec R :=
  ![X 1*Z 2-X 2*Z 1,X 2*Z 0-X 0*Z 2,X 0*Z 1-X 1*Z 0]

def tangent (X Z : Vec R) (z : R) : Vec R :=
  ![2*X 2-z*Z 2,0,-(2*X 0-z*Z 0)]

def direction (X Z : Vec R) (z c : R) : Vec R :=
  pole X Z + c • tangent X Z z

def combine (O : Signals R) (x : Vec R) : Blocks R :=
  ⟨∑ j, x j • (O j).a, ∑ j, x j • (O j).b,
   ∑ j, x j • (O j).c, ∑ j, x j • (O j).d⟩

def system (z c i : R) (O : Signals R) : Terms R :=
  terms (square z) (generators i) (generators (-i))
    (split z (combine O (direction (tx O) (tz O) z c)))

def normSq (x : Vec R) := ∑ j, x j ^ 2

def change (φ : R →+* S) (O : Signals R) : Signals S := fun i => (O i).map φ

variable (φ : R →+* S)

theorem pauli_map (i : R) (j : Fin 3) : φ.mapMatrix (pauli i j) = pauli (φ i) j := by
  ext a b
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp [pauli]

theorem tensor_map (A B : M 2 R) :
    φ.mapMatrix (tensor A B) = tensor (φ.mapMatrix A) (φ.mapMatrix B) := by
  ext i j
  exact map_mul φ _ _

theorem generators_map (i : R) :
    family φ (generators i) = generators (φ i) := by
  funext j
  simp only [generators,family,smul_map,map_mul,tensor_map,pauli_map,map_one]

theorem gate_map (a b c d : R) :
    φ.mapMatrix (gate a b c d) = gate (φ a) (φ b) (φ c) (φ d) := by
  have r (A B C D : M 4 R) : φ.mapMatrix (fromBlocks A B C D) =
      fromBlocks (φ.mapMatrix A) (φ.mapMatrix B) (φ.mapMatrix C) (φ.mapMatrix D) := by
    ext i j; cases i <;> cases j <;> rfl
  rw [gate,gate,r,smul_map,smul_map,smul_map,smul_map,map_one]

theorem tilt_map (i : R) (x : Vec R) :
    φ.mapMatrix (tilt i x) = tilt (φ i) (φ ∘ x) := by
  simp only [tilt,gate_map,map_sub,map_add,map_mul,map_neg,Function.comp_apply]

theorem obs_map (i : R) (V Vc : M 8 R) (x : Vec R) :
    (obs i V Vc x).map φ = obs (φ i) (φ.mapMatrix V) (φ.mapMatrix Vc) (φ ∘ x) := by
  have e (X : Full R) : (extract X).map φ = extract (φ.mapMatrix X) := rfl
  rw [obs,e,map_mul,map_mul,tilt_map]
  rfl

theorem signals_map (i : R) (V Vc : M 8 R) :
    change φ (signals i V Vc) = signals (φ i) (φ.mapMatrix V) (φ.mapMatrix Vc) := by
  funext j
  have t : φ ∘ (Pi.single j 1 : Vec R) = Pi.single j 1 := by
    funext k
    by_cases hj : k = j
    · subst k; simp
    · simp [hj]
  exact (obs_map φ i V Vc (Pi.single j 1)).trans (by rw [t];rfl)

theorem tx_map (O : Signals R) : φ ∘ tx O = tx (change φ O) := by
  funext j
  simp only [tx,Function.comp_apply,map_mul,map_pow,half,map_ofNat,trace_map,map_add,change,Blocks.map]

theorem tz_map (O : Signals R) : φ ∘ tz O = tz (change φ O) := by
  funext j
  simp only [tz,Function.comp_apply,map_mul,map_pow,half,map_ofNat,trace_map,map_sub,change,Blocks.map]

theorem direction_map (X Z : Vec R) (z c : R) :
    φ ∘ direction X Z z c = direction (φ ∘ X) (φ ∘ Z) (φ z) (φ c) := by
  funext j
  fin_cases j <;> simp [direction,pole,tangent,map_ofNat]

theorem combine_map (O : Signals R) (x : Vec R) :
    (combine O x).map φ = combine (change φ O) (φ ∘ x) := by
  simp only [combine,Blocks.map,map_sum,smul_map,change,Function.comp_apply]

theorem system_map (z c i : R) (O : Signals R) :
    (system z c i O).map φ = system (φ z) (φ c) (φ i) (change φ O) := by
  rw [system,terms_map,square_map,generators_map,generators_map,map_neg,
    split_map,combine_map,direction_map,tx_map,tz_map]
  rfl

end SU8.SpinChart
