import SU8.OutsideDef
import SU8.RightEmit

/-! Determinant phases, shared azimuths, and the final exterior tables. -/
open Matrix SU8.Fiber SU8.Marker SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped Kronecker ComplexConjugate
noncomputable section
namespace SU8.ExteriorPhase

theorem pair_scale (a : Circle) (X : M4) :
    pairGate (a.val • X) = a.val • pairGate X := rfl

theorem left_phase (a μ v : Circle) (A T : D) :
    (a.val • A) * diagonal (broadcast μ v) * Tᴴ =
      (a.val * conj μ.val) • (A * zz2 v * Tᴴ) := by
  rw [broadcast_eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_mul]

theorem right_phase (c μ v : Circle) (R T : D) :
    Tᴴ * (diagonal (broadcast μ v))ᴴ * (c.val • R) =
      (μ.val * c.val) • (Tᴴ * (zz2 v)ᴴ * R) := by
  rw [broadcast_eq,conjTranspose_smul,Complex.star_def,starRingEnd_self_apply,
    Matrix.mul_smul Tᴴ,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

/-- Both exterior syntheses for a general unitary CSD. The order is
v, then η, then ξ. Only the two SU(4) constructions choose angles. -/
theorem exact_outside (hl : Left) (hr : Right) : ExactOutside AxisTheorem.generators := by
  intro A B' R S ha hb hu hs hd hf w v
  obtain ⟨a,b,c,d,had,hbd,hcd,hdd,he⟩ := fourths ha hb hu hd
  obtain ⟨X,hX,hA⟩ := strip ha a had
  obtain ⟨Y,hY,hB⟩ := strip hb b hbd
  obtain ⟨R',hR',hR⟩ := strip hu c hcd
  obtain ⟨S',hS',hS⟩ := strip hs d hdd
  obtain ⟨μ,p,q,hp,hp',hq,hq'⟩ := split a b c d he
  rw [hA,hB] at hf
  obtain ⟨z,hleft⟩ := hl hX hY (marker (a:=a) (b:=b) hf)
  obtain ⟨η,chooseRight⟩ := hr hR' hS' z
  rw [hA,hB,hR,hS,pair_scale,pair_scale,pair_scale,pair_scale]
  obtain ⟨ξ,r,t,f,hL⟩ := hleft η
  obtain ⟨s,k,g,l,m,n,J,K,hn,hJ,hK,hR0,hS0⟩ := chooseRight ξ
  obtain ⟨left,xl,yl,el⟩ := left_emit hL p w
  obtain ⟨right,xr,yr,er⟩ := right_emit l m n hn J K hJ hK q v
  refine ⟨⟨left,right,broadcast μ z,broadcast_unit μ z,ξ,η,r,s,t,k,f,g,xl,yl,xr,yr,?_,?_⟩⟩
  · rw [el,Matrix.mul_assoc,(z_ctrl p _ _).1,left_phase,left_phase,hp,hp']
  · rw [er,(z_ctrl q _ _).2,right_phase,right_phase,hq,hq',hR0,hS0]

theorem weaken {E : Triple} (h : ExactOutside E) : OutsideCover E := by
  intro A B' R S ha hb hu hs hd hf w v
  exact ⟨fun _ => pairGate R,tendsto_const_nhds,
    fun _ => h A B' R S ha hb hu hs hd hf w v⟩

theorem direct {E : Triple} (h : ExactOutside E) (U : Gate) (hu : U ∈ SU T) :
    ∃ x : QIS63, decode x = U := by
  obtain ⟨s,w,v,hl,hr⟩ := reduce_real U hu E
  obtain ⟨q⟩ := h s.A s.B s.R s.S s.ha s.hb s.hr s.hs (s.determinants hu) s.zero w v
  apply s.from_boundaries
  rw [hl,hr]
  exact q

end SU8.ExteriorPhase
