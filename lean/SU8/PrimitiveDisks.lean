import SU8.PrimitiveTransfer

/-! The disk program reads the primitive interpolant with positive leading
coefficient. Its real disks also index the original reduced equation. -/
open Matrix SU8.Reply SU8.IsolationDisk SU8.GridInterpolant SU8.Refinement
open SU8.ProxyProgram SU8.PolynomialProgram SU8.Compiler SU8.Interpolant
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

attribute [local irreducible] program source
variable {R : Input} {U : Proxy.M 7} {p : ℕ}
def primitivePoly (p : ℕ) (R : Input) := oriented (equation (source p R))

def primitiveList (p : ℕ) (R : Input) :=
  RootIsolation.isolate 294 (height p) (primitivePoly p R)

theorem primitive_data (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    RootIsolation.Data 294 (height p) (primitivePoly p R) :=
  normalized_data (data_spec hu h)

theorem primitive_complete (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Complete (primitivePoly p R) (primitiveList p R) (label (primitivePoly p R)) :=
  (primitive_data hu h).complete (by decide)

theorem primitive_original (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Complete (equation (source p R)) (primitiveList p R) (label (primitivePoly p R)) :=
  complete_transfer (data_spec hu h).nonzero (primitive_complete hu h)

theorem primitive_input (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    RootScan.Inputs (data program (vector p R)) (source p R)
      (primitivePoly p R) (signInput program (vector p R)) (k program) (height p) := by
  have d := primitive_data hu h
  have e := input_data hu h
  refine ⟨d.degree,fun y hy => ?_,e.order,e.sign,d.small,e.width.2⟩
  exact (real_zero _ _).mp ((roots_eq (data_spec hu h).nonzero y).mp
    ((real_zero _ _).mpr (e.roots _ hy)))

theorem primitive_selection (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    (centres (primitiveList p R)).length ≤ 294 ∧
      ∃ z t, ProxyProgram.selected program p R (primitiveList p R) = some t ∧ Accurate t z ∧
        First (ProxyProgram.V p R) (source p R) z ∧ 0 < parameter z ∧ chart (parameter z) = z := by
  obtain ⟨hs,_,hc⟩ := ready hu h
  have hm := branches hu h
  have hf := frames hu h
  obtain ⟨r,_,hr⟩ := certified_proxy hu h
  have law := PaperTests.projection hs hc hf
  obtain ⟨_,z,hz,hv,_,_,_,_,hl⟩ :=
    hs.choose (hs.orders hm) (PhysicalRoot (ProxyProgram.V p R)) (projected r.1 hr law)
  have u : First (ProxyProgram.V p R) (source p R) z := ⟨hz,hv,hl⟩
  obtain ⟨len,t,f,g⟩ := RootScan.ordered hs hm hc (fun y _ => hf.physical y) u
    (primitive_input hu h) (positive_height p) (calibrate 294 (k program)).choose_spec
    (links hs hm (primitive_original hu h))
  exact ⟨len,z,t,f,g,u,parameter_positive z,inverse_chart z⟩

end SU8.ExactTables
