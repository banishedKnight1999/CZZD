import SU8.ProjectionDisks
import SU8.PolynomialIsolation

/-! Correctness of the coefficient-based root program for the
actual input. The disk list and all refinement requests are
determined by the 295-sample interpolant. -/
open Polynomial
open Matrix SU8.Reply SU8.IsolationDisk SU8.Word SU8.PhysicalAudit
open SU8.PaperTests SU8.Encoding SU8.GridInterpolant SU8.Refinement
open SU8.ProxyProgram SU8.PolynomialProgram SU8.Compiler
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ExactTables

theorem disk_count {p : ℤ[X]} {l : List Disk} {u : Disk → ℂ}
    (h : Complete p l u) (hp : p ≠ 0) : l.length ≤ p.natDegree := by
  have e : l.map u ⊆ IsolationDisk.spectrum p := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact (in_spectrum hp _).mpr (h.valid _ ha).root
  rw [← List.length_map (f:=u)]
  classical
  have j : (l.map u).toFinset ⊆ (IsolationDisk.spectrum p).toFinset :=
    fun _ hz => List.mem_toFinset.mpr (e (List.mem_toFinset.mp hz))
  rw [← List.toFinset_card_of_nodup h.unique]
  exact (Finset.card_le_card j).trans ((List.toFinset_card_le _).trans (IsolationDisk.length p))

set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

def computed (p : ℕ) (R : Input) :=
  RootIsolation.isolate 294 (height p) (equation (source p R))

attribute [local irreducible] program source

theorem data_spec {p : ℕ} {R : Input} {U : Proxy.M 7}
    (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    RootIsolation.Data 294 (height p) (equation (source p R)) := by
  have e := input_data hu h
  exact ⟨e.degree,ne_zero_of_natDegree_gt (show 0 < (equation (source p R)).natDegree by rw [e.degree];decide),positive_height _,e.width.1⟩

theorem isolation {p : ℕ} {R : Input} {U : Proxy.M 7}
    (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Complete (equation (source p R)) (computed p R) (label (equation (source p R))) :=
  (data_spec hu h).complete (by decide)

open SU8.Budget in
theorem ordered_accuracy (ε : ℝ) (h₀ : 0 < ε) (h₁ : ε < 1)
    (R : Input) (U : Proxy.M 7) (hu : Uᴴ * U = 1) (hd : U.det = 1)
    (hin : ‖asMatrix R - U‖ ≤ 1/2^(Encoding.precision ε+37)) :
    let p := Encoding.precision ε
    let s := source p R
    let l := computed p R
    Complete (equation s) l (label (equation s)) ∧ l.length ≤ 294 ∧
    (equation s).natDegree = 294 ∧ (centres l).length ≤ 294 ∧
    (∃ z t, ProxyProgram.selected program p R l = some t ∧ Accurate t z ∧
      First (ProxyProgram.V p R) s z ∧ 0 < parameter z ∧ chart (parameter z) = z) ∧
    (∃ (w : Code p) (r : ℚ), Certifies p (asMatrix R) U w ∧
      (∃ x : Domain, matrix8 x = output w) ∧ output w ∈ SU (Fin 8) ∧ QMat (output w) ∧
      (r:ℝ) = Encoding.bound p (asMatrix R) (output w) ∧
      ‖output w - U‖ ≤ (r:ℝ) ∧ (r:ℝ) < eta p ∧ eta p ≤ ε ∧
      ∀ T : Mat8, ‖asMatrix R-T‖ ≤ 1/2^(p+37) → ‖output w-T‖ ≤ (r:ℝ)) ∧
    bits p = 63*p+569+2*Nat.log 2 (p+1) := by
  have unit : FixedProxy.certified U := ⟨hu,hd⟩
  have d := isolation unit hin
  obtain ⟨e,m,a,w,b,_⟩ := from_disks ε h₀ h₁ R U hu hd hin _ _ d
  exact ⟨d,(disk_count d (data_spec unit hin).nonzero).trans_eq e,e,m,a,w,b⟩

end SU8.ExactTables
