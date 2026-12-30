import SU8.ProjectedColumn

/-! The computed common vector simultaneously intertwines both
Gram pairs. The selected cubic root gives the trace constraint. -/
open Matrix SU8.Junction SU8.RightAlignment SU8.Fiber SU8.Cartan SU8.Word SU8.Reconstruct
open SU8.SignTable SU8.CompilerRun SU8.Circuit
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.InputCubic
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def cosPart (d : Samples) :=
  ru (instanceData d).x (instanceData d).y (angle d).val.re (angle d).val.im

def sinPart (d : Samples) :=
  rd (instanceData d).x (instanceData d).y (angle d).val.re (angle d).val.im

def column (d : Samples) := projected (instanceData d).s (cosPart d) (sinPart d)
def spinor (d : Samples) := quatW (normalize4 (shared (instanceData d).s (cosPart d) (sinPart d)))
def herm (d : Samples) := Complex.I • (rowQ (column d) * (rowQ (instanceData d).s)ᴴ)

theorem computed_bare (d : Samples) :
    let g := instanceData d
    let w := column d
    let r := spinor d
    let C := raw g.s w g.x g.y
    let D := raw g.s (-w) g.x g.y
    dot w w = 1 ∧ dot g.s w = 0 ∧ r ∈ SU B ∧
      C*Cᴴ*r=r*(Cᴴ*C) ∧ D*Dᴴ*r=r*(Dᴴ*D) ∧
      (trace (quatW g.t * r*(Cᴴ*C - Dᴴ*D))).im = 0 ∧ Cᴴ*C ≠ Dᴴ*D := by
  have h := valid_data d
  exact regular_bare_formula h.nonzero h.unit h.minors h.common _ _ (angle_ok d).1 (angle_ok d).2

theorem herm_ok (d : Samples) : (herm d)ᴴ = herm d ∧ Un (herm d) ∧ trace (herm d) = 0 := by
  obtain ⟨a,b,_⟩ := computed_bare d
  have u := Sectors.su_mul (rowQ_su _ a) (Sectors.su_adj (rowQ_su _ (valid_data d).unit))
  have z : trace (rowQ (column d) * (rowQ (instanceData d).s)ᴴ) = 0 := by
    rw [rowQ_pairing,b];simp
  have hu := Sectors.un_of_su u
  refine ⟨?_,?_,?_⟩
  · rw [herm,conjTranspose_smul,Complex.star_def,Complex.conj_I,zero_skew u z,
      neg_smul,smul_neg,neg_neg]
  · rw [Un,herm,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    exact hu
  rw [herm,trace_smul,z,smul_zero]

theorem cosPart_cost : Ok live cosPart :=
  ru_cost (fields_cost instanceData_cost).snd.fst (fields_cost instanceData_cost).snd.snd.fst
    angle_cost.val.re angle_cost.val.im

theorem sinPart_cost : Ok live sinPart :=
  rd_cost (fields_cost instanceData_cost).snd.fst (fields_cost instanceData_cost).snd.snd.fst
    angle_cost.val.re angle_cost.val.im

theorem column_cost : Ok live column :=
  projected_cost (fields_cost instanceData_cost).fst cosPart_cost sinPart_cost

theorem spinor_cost : Ok live spinor :=
  RegularShift.quaternion_cost (RegularShift.normalize_cost
    (shared_cost (fields_cost instanceData_cost).fst cosPart_cost sinPart_cost))

theorem herm_cost : Ok live herm :=
  ((rowQ_cost column_cost).mul (rowQ_cost (fields_cost instanceData_cost).fst).adj).scale (Ok.I live)

end SU8.InputCubic
