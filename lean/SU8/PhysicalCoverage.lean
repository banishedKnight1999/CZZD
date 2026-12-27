import SU8.Coverage
import SU8.PhysicalAudit

/-! Theorem 10.1 in ordinary lexicographic computational-basis coordinates.
All three-qubit inputs and outputs are concrete 8 by 8 matrices. The map
uses precisely the displayed product of unit spheres, the fixed native
coupling at +π/4, and the prescribed two missing edges.
-/
open Matrix SU8.Word SU8.Reconstruct
noncomputable section
namespace SU8.PhysicalAudit

theorem physical_onto : Set.range physical = (SU T : Set Gate) :=
  physical_image.trans Coverage.image

/-- The native (uncompensated) output Z circle is supplied directly. -/
def native (p : Domain) := physical (fields p)

theorem native_onto : Set.range native = (SU T : Set Gate) := by
  rw [← physical_onto]
  ext U
  constructor
  · rintro ⟨p,rfl⟩;exact ⟨fields p,rfl⟩
  · rintro ⟨x,rfl⟩;exact ⟨fields.symm x,congrArg physical (fields.apply_symm_apply x)⟩

def packedParam (u : Param) : Param :=
  (u.1,u.2.1,u.2.2.1,
    (u.2.2.2.1.1,times u.2.2.2.1.2.1 quarter,u.2.2.2.1.2.2.1,u.2.2.2.1.2.2.2),
    u.2.2.2.2)

theorem native_continuous : Continuous native := by
  have h : Continuous packedParam := by
    unfold packedParam times;fun_prop
  have e : native = fun p => decode (layout (packedParam (groupFields p))) :=
    funext fun p => (decode_pack (fields p)).symm
  rw [e]
  exact (continuous_program 8).comp (h.comp groupFields.continuous)

def index : T ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl B) (finProdFinEquiv (m:=2) (n:=2))).trans finProdFinEquiv

theorem indexing (a b c : B) : (index (a,b,c)).val = 4*a.val+2*b.val+c.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

abbrev Gate8 := Matrix (Fin 8) (Fin 8) ℂ

def matrix8 (p : Domain) : Gate8 := (physical (fields p)).submatrix index.symm index.symm

theorem matrix8_continuous : Continuous matrix8 :=
  native_continuous.matrix_submatrix _ _

theorem relabel {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (e : n ≃ m) {U : Matrix m m ℂ} (hu : U ∈ SU m) :
    U.submatrix e e ∈ SU n := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at hu ⊢
  rw [conjTranspose_submatrix,submatrix_mul_equiv,hu.1,submatrix_one_equiv,
     det_submatrix_equiv_self,hu.2]
  exact ⟨rfl,rfl⟩

theorem matrix8_special (p : Domain) : matrix8 p ∈ SU (Fin 8) :=
  relabel index.symm (show native p ∈ SU T from
    (Set.ext_iff.mp native_onto (native p)).mp ⟨p,rfl⟩)

/-- Exact equality of matrices, for every special unitary input. -/
theorem matrix8_exact (U : Gate8) :
    (∃ p : Domain, matrix8 p = U) ↔ Uᴴ * U = 1 ∧ U.det = 1 := by
  rw [← star_eq_conjTranspose,← mem_unitaryGroup_iff',← mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨p,rfl⟩;exact matrix8_special p
  · intro hu
    obtain ⟨p,hp⟩ := (Set.ext_iff.mp native_onto _).mpr (relabel index hu)
    refine ⟨p,?_⟩
    ext i j
    change physical (fields p) = _ at hp
    simp [matrix8,hp]

def nativeSU (p : Domain) : SU (Fin 8) := ⟨matrix8 p,matrix8_special p⟩

theorem physical_coverage : Continuous nativeSU ∧ Function.Surjective nativeSU := by
  refine ⟨matrix8_continuous.subtype_mk _,?_⟩
  intro U
  have h := U.property
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose] at h
  obtain ⟨p,hp⟩ := (matrix8_exact U.val).mpr h
  exact ⟨p,Subtype.ext hp⟩

end SU8.PhysicalAudit
