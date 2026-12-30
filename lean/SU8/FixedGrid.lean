import SU8.PaperRun
import SU8.ProxyResidue

/-! A single finite residue condition on the symbolic formulas
suffices for all precisions and all targets. -/
open Polynomial SU8.SourceForms SU8.PaperRun SU8.ProxyProgram SU8.Proxy
open SU8.ReducedTransfer SU8.PaperCertificate SU8.ResidueData SU8.Reply
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.ProxyResidue
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

def agreesAt (a b : F[X]) :=
  ∀ i : Fin 655, eval (i.val:F) a = eval (i.val:F) b

structure Fixed (t : Template) : Prop where
  p : ∀ d : F, d ≠ 0 → agreesAt ((pi t).map (atResidue d)) anchor.P
  a : ∀ d : F, d ≠ 0 → agreesAt ((aux t.left*aux t.right).map (atResidue d)) anchor.A
  q : ∀ d : F, d ≠ 0 → agreesAt ((q t).map (atResidue d)) anchor.Q
  e : ∀ d : F, d ≠ 0 → agreesAt ((e t).map (atResidue d)) anchor.E
  leading : ∀ d : F, d ≠ 0 → agreesAt ((t.t.b 3).map (atResidue d)) (Residue.Code.L Lam).value
  linear : ∀ d : F, d ≠ 0 → agreesAt ((SourceForms.linear t).map (atResidue d)) (Residue.Code.L T1).value

variable {p : ℕ} {R : Input} {U : M 7} {t : Template}

theorem check_at (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37))
    (f : (BitCost.Symbols Index)[X]) (a : F[X])
    (hf : ∀ d : F, d ≠ 0 → agreesAt (f.map (atResidue d)) a) :
    Check (f.map (MvPolynomial.eval (vector p R))) a := by
  obtain ⟨d,hd,e⟩ := evaluation hu h
  unfold Check
  rw [map_map,e]
  exact hf _ hd

theorem nodes (hu : FixedProxy.certified U) (h : ‖asMatrix R-U‖ ≤ 1/2^(p+37))
    (hf : Fixed t) : Nodes (tables t p R) := by
  have a := check_at hu h _ _ hf.p
  have b := check_at hu h _ _ hf.a
  have c := check_at hu h _ _ hf.q
  have d := check_at hu h _ _ hf.e
  have l := check_at hu h _ _ hf.leading
  have k := check_at hu h _ _ hf.linear
  rw [pi_map] at a
  rw [Polynomial.map_mul,aux_map,aux_map] at b
  rw [q_map] at c
  rw [e_map] at d
  rw [SourceForms.linear,det_map] at k
  exact ⟨a,b,c,d,l,k⟩

end SU8.ProxyResidue
