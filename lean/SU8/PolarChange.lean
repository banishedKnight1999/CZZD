import SU8.PolarPolynomial

/-! Base change for the scaled equations, including evaluation in
the cubic quotient at the modular interpolation nodes. -/
open Matrix SU8.Radical
noncomputable section
namespace SU8.PolarPolynomial
set_option maxRecDepth 5000
set_option maxHeartbeats 1250000

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (φ : R →+* S) {n : ℕ}

theorem trace_map (A : M n R) : φ A.trace = (φ.mapMatrix A).trace :=
  AddMonoidHom.map_trace φ A

theorem smul_map (a : R) (A : M n R) :
    φ.mapMatrix (a • A) = φ a • φ.mapMatrix A := by
  ext i j
  exact map_mul φ a (A i j)

theorem transpose_map (A : M n R) :
    φ.mapMatrix Aᵀ = (φ.mapMatrix A)ᵀ := rfl

theorem split_map (z : R) (o : Blocks R) :
    (split z o).map φ = split (φ z) (o.map φ) := by
  simp only [Split.map,split,Blocks.map,map_add,map_sub,smul_map,map_mul,scale,half,map_ofNat]

theorem square_map (z : R) : φ (square z) = square (φ z) := by simp only [square,map_add,map_pow,map_ofNat]

theorem wedge_map (U V : Family R) (A B : M 4 R) :
    φ.mapMatrix (wedge U V A B) =
      wedge (family φ U) (family φ V) (φ.mapMatrix A) (φ.mapMatrix B) := by
  ext i j
  change φ (half R ^ 2 * ((V j)ᵀ * Aᵀ * U i * B).trace) = _
  simp only [map_mul,map_pow,half,map_ofNat,trace_map,transpose_map]
  rfl

theorem score_map (X Y : M 3 R) :
    φ (score X Y) = score (φ.mapMatrix X) (φ.mapMatrix Y) := by
  simp only [score,RingHom.map_det,map_mul,map_add,map_sub,transpose_map]

theorem reduced_map (W : R) (U V : Family R) (A B : M 4 R) :
    φ (reduced W U V A B) =
      reduced (φ W) (family φ U) (family φ V) (φ.mapMatrix A) (φ.mapMatrix B) := by
  simp only [reduced,score_map,map_add,smul_map,wedge_map]

theorem mapped_base (q : R) (A : M n R) :
    (change φ (rfl : φ q = φ q)).mapMatrix ((base q).mapMatrix A) =
      (base (φ q)).mapMatrix (φ.mapMatrix A) := by
  apply Matrix.ext
  exact fun i j => change_base φ (rfl : φ q = φ q) (A i j)

theorem mapped_family (q : R) (U : Family R) :
    family (change φ (rfl : φ q = φ q)) (family (base q) U) =
      family (base (φ q)) (family φ U) := funext fun i => mapped_base φ q (U i)

theorem affine_map (q : R) (A B : M 4 R) :
    (change φ (rfl : φ q = φ q)).mapMatrix (affine q A B) =
      affine (φ q) (φ.mapMatrix A) (φ.mapMatrix B) := by
  rw [affine,affine,map_add,smul_map,change_root,mapped_base,mapped_base]

theorem marker_map (W q : R) (U V : Family R) (A B L J : M 4 R) :
    change φ (rfl : φ q = φ q) (marker W q U V A B L J) =
      marker (φ W) (φ q) (family φ U) (family φ V) (φ.mapMatrix A) (φ.mapMatrix B)
        (φ.mapMatrix L) (φ.mapMatrix J) := by
  rw [marker,marker,reduced_map,change_base,mapped_family,mapped_family,affine_map,affine_map]

def first (W q : R) (U V : Family R) (A B L J : M 4 R) :=
  (marker W q U V A B L J).a

def second (W q : R) (U V : Family R) (A B L J : M 4 R) :=
  (marker W q U V A B L J).b

theorem terms_map (W : R) (U V : Family R) (o : Split R) :
    (terms W U V o).map φ = terms (φ W) (family φ U) (family φ V) (o.map φ) := by
  have a (q : R) (A B L J : M 4 R) := congrArg Pair.a (marker_map φ W q U V A B L J)
  have b (q : R) (A B L J : M 4 R) := congrArg Pair.b (marker_map φ W q U V A B L J)
  simp only [change_a] at a
  simp only [change_b] at b
  change ∀ q A B L J, φ (first W q U V A B L J) =
    first (φ W) (φ q) (family φ U) (family φ V) (φ.mapMatrix A) (φ.mapMatrix B)
      (φ.mapMatrix L) (φ.mapMatrix J) at a
  change ∀ q A B L J, φ (second W q U V A B L J) =
    second (φ W) (φ q) (family φ U) (family φ V) (φ.mapMatrix A) (φ.mapMatrix B)
      (φ.mapMatrix L) (φ.mapMatrix J) at b
  have ea (x y : R) (G H : Family R) (A B L J : M 4 R) :
      (marker x y G H A B L J).a = first x y G H A B L J := rfl
  have eb (x y : R) (G H : Family R) (A B L J : M 4 R) :
      (marker x y G H A B L J).b = second x y G H A B L J := rfl
  have ec (x y : S) (G H : Family S) (A B L J : M 4 S) :
      (marker x y G H A B L J).a = first x y G H A B L J := rfl
  have ed (x y : S) (G H : Family S) (A B L J : M 4 S) :
      (marker x y G H A B L J).b = second x y G H A B L J := rfl
  simp only [terms,Terms.map,Split.map,ea,eb,ec,ed,a,b,cubic,gram₀,gram₁,sumPair,productPair,
    polar₀,polar₁,disc,scale,half,trace_map,smul_map,map_add,map_mul,map_sub,map_pow,map_ofNat]

theorem matrix_comp (ψ : S →+* T) (A : M n R) :
    ψ.mapMatrix (φ.mapMatrix A) = (ψ.comp φ).mapMatrix A := rfl

theorem family_comp (ψ : S →+* T) (U : Family R) :
    family ψ (family φ U) = family (ψ.comp φ) U := rfl

end SU8.PolarPolynomial
