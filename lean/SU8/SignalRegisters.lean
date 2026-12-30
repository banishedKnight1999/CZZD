import SU8.LiftedPair

/-! The two transfer columns use the same numerator and
denominator as root selection. The common scaling cancels in the
final normalization. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.CompilerRun
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open Matrix SU8.ComplexTables SU8.SpinChart SU8.TransferK
open SU8.PolarPolynomial

theorem source_entry (j : ProxyProgram.Index) :
    Ok live (fun d => hom (v d) (ProxySymbols.vars j)) :=
  (vector_int j).cx.congr fun _ => by rw [variable_at,Complex.ofReal_intCast]

theorem numerator_scaled : Ok live (fun d => positive (v d)) := by
  apply Ok.matrix
  intro i j
  exact ((source_entry none).pow 1007).mul ((source_entry _).add ((Ok.I live).mul (source_entry _)))

theorem scale_number : Reg live (fun d => magnitude (digits d) (rawInput d)) :=
  (vector_int none).pow 1008

theorem target_cost : Ok live target := by
  apply (numerator_scaled.scale scale_number.cx.cinv).congr
  intro d
  rw [(scales d).scaled,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (scales d).pos.ne')]

theorem tilt_single (i : Fin 3) :
    Ok live (fun _ => tilt Complex.I (Pi.single i 1)) := by
  have a (j : Fin 3) : Ok live (fun _ => (Pi.single i 1 : Vec ℂ) j) := by
    by_cases e : j = i
    · subst j;simpa only [Pi.single_eq_same] using Ok.one live ℂ
    simpa [Pi.single_eq_of_ne e] using Ok.zero live ℂ
  have b := Ok.one live (M 4 ℂ)
  exact Ok.blocks (b.scale (a 2)) (b.scale ((a 0).sub ((a 1).mul (Ok.I live))))
    (b.scale ((a 0).add ((a 1).mul (Ok.I live)))) (b.scale (a 2).neg)

def signal (j : Fin 3) (d : Samples) :=
  blocks (positive (v d)) * tilt Complex.I (Pi.single j 1) * (blocks (negative (v d)))ᵀ

theorem signal_cost (j : Fin 3) : Ok live (signal j) := by
  have h := numerator_scaled.submatrix idx idx
  apply ((h.mul (tilt_single j)).mul h.adj).congr
  intro d
  rw [signal,ComplexTables.adjoint];rfl

theorem half_cost : Ok live (fun _ => half ℂ ^ 3) := by
  apply Ok.pow
  simpa [half] using Ok.int live ℂ 505

theorem x_cost : Ok live (fun d => RealPlane.X (v d)) := by
  apply Ok.array
  intro j
  have h := signal_cost j
  exact (half_cost.mul ((h.submatrix Sum.inl Sum.inr).add
    (h.submatrix Sum.inr Sum.inl)).trace).re.ok

theorem z_cost : Ok live (fun d => RealPlane.Z (v d)) := by
  apply Ok.array
  intro j
  have h := signal_cost j
  exact (half_cost.mul ((h.submatrix Sum.inl Sum.inl).sub
    (h.submatrix Sum.inr Sum.inr)).trace).re.ok

end SU8.CompilerRun
