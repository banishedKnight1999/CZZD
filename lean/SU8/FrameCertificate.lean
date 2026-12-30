import SU8.CodeProxy

/-! Recover the CSD in the selected frame, factor its four
blocks and round the resulting circuit. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Budget SU8.Fiber
open SU8.FixedProxy SU8.TransferK SU8.Selection SU8.ParamLine SU8.Rotation
open SU8.AxisTheorem SU8.Physical SU8.CenterBridge SU8.Encoding
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Compiler
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def Fits (V : Proxy.M 7) (t : ℝ) (x : S2) :=
  Balanced (blocks V) (x,y t) ∧ Pass generators (K (blocks V) (x,y t))

theorem wires (i : T) : TransferK.idx (wireIso i) = index i := by
  rcases i with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

theorem standard (V : Proxy.M 7) :
    toGate (blocks V) = V.submatrix index index := by
  ext i j
  change V (TransferK.idx (wireIso i)) (TransferK.idx (wireIso j)) = _
  rw [wires,wires];rfl

theorem special {V : Mat8} (hv : normalized 8 V) : V ∈ SU (Fin 8) := by
  rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff',star_eq_conjTranspose]
  exact hv

theorem from_frame {V : Proxy.M 7} (hV : certified V) {t : ℝ} {x : S2}
    (e : Fits V t x) :
    ∃ z : QIS63, (decode z).submatrix index.symm index.symm = V := by
  obtain ⟨u,A,B,R,S,ha,hb,hr,hs,hf,had,hbc,_,hz⟩ :=
    reconstruct_real (TransferK.unitary hV.1) generators t x e.1
      (a:=1) one_pos (by simpa using e.2)
  let U := toGate (blocks V)
  have hu : U ∈ SU T := by
    rw [show U = V.submatrix index index from standard V]
    exact relabel index (special (normalize hV))
  obtain ⟨r,hr'⟩ := input_word x
  obtain ⟨p,q,hp⟩ := balanced_pairs u had hbc
  let l := packet (rotY (flip (half t)))
  have h : U = front (spinGate l) * ctrl (pairGate A) (pairGate B) * center (phasesOf u) *
      ctrl (pairGate R) (pairGate S) * front (spinGate r) := by
    simpa only [toGate_mul,real_output,hr',local_front,l,packet_eval,
      core_center,diag_ctrl,Matrix.mul_assoc] using congrArg toGate hf
  let s : Reduction U generators := ⟨l,r,u,A,B,R,S,p,q,ha,hb,hr,hs,had,hbc,hz,hp,h⟩
  obtain ⟨j⟩ := Coverage.boundaries A B R S ha hb hr hs (s.determinants hu) hz
    (flip (half t)) (unpack r)
  have use : Boundaries (spinGate s.l) (spinGate s.r)
      (pairGate s.A) (pairGate s.B) (pairGate s.R) (pairGate s.S) := by
    change Boundaries (spinGate (packet _)) (spinGate r) _ _ _ _
    rw [packet_eval]
    exact j
  obtain ⟨z,eq⟩ := s.from_boundaries use
  refine ⟨z,?_⟩
  rw [eq,show U = V.submatrix index index from standard V]
  ext i j; simp

variable {p : ℕ} {R U V : Proxy.M 7}

def Rounded (p : ℕ) (R U V : Mat8) :=
  ∃ (z : QIS63) (w : Code p), (decode z).submatrix index.symm index.symm = V ∧
    Matches p (table w.2) z ∧ Certifies p R U w

theorem finish (hp : 1 ≤ p) (hin : ‖R-U‖ ≤ 1/2^(p+37))
    (hV : certified V) (hv : Proxy.frobenius (V-U) < eta p / 4096)
    {t : ℝ} {x : S2} (e : Fits V t x) : Rounded p R U V := by
  obtain ⟨z,hz⟩ := from_frame hV e
  obtain ⟨a,ha⟩ := round_table p z
  obtain ⟨q,hq⟩ := proxy_round hp hin hv hz ha
  exact ⟨z,(q,a),hz,ha,hq⟩

theorem regular_route (hp : 1 ≤ p) (hu : certified U) (hin : ‖R-U‖ ≤ 1/2^(p+37)) :
    ∃ (V : Proxy.M 7) (N : Proxy.Mat Proxy.G 7) (d : ℤ) (t : ℝ) (x : S2),
      regulated p V U X₀ Y₀ N d ∧ Regular (blocks V) ∧ 0 ≤ t ∧ Fits V t x ∧
      Rounded p R U V := by
  obtain ⟨V,N,d,hv,hr,t,x,ht,hb,he,_⟩ := ProxySelection.target p R U hu hin
  exact ⟨V,N,d,t,x,hv,hr,ht,⟨hb,he⟩,finish hp hin hv.1 hv.2.1 (t:=t) (x:=x) ⟨hb,he⟩⟩

end SU8.Compiler
