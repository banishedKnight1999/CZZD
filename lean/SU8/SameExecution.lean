import SU8.TheoremTwoUniform
import SU8.PayloadSize

/-! The binary output encodes the rounded eight-layer circuit
and a 44-bit certificate for the same circuit. -/
open Matrix SU8.Reply SU8.Encoding SU8.Circuit SU8.CompilerRun
open SU8.Word SU8.PhysicalAudit SU8.OutputCost SU8.Budget
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.EndToEnd
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
open SU8.Generator SU8.UniformCompiler SU8.BitCost SU8.Serial

variable {p : ℕ} {c : TwoPass} {g : GeneratorPair}

theorem packed_input (R : Input) : fitsInput (packet R).length R := packet_bound R

def Tracks (p : ℕ) (s : Strs) (R : Input) (U : Proxy.M 7) :=
  ∃ d : Samples, rawInput d = R ∧ digits d = p ∧ d.1.1 = (packet R).length ∧
    s = (wordBits d,evidence d) ∧ Correct d U

theorem tracks_verified {s : Strs} {R : Input} {U : Proxy.M 7}
    (h : Tracks p s R U) : Verified p s R U := by
  obtain ⟨d,rfl,rfl,_,rfl,v⟩ := h
  exact reply d _ v

theorem exact_run (h : Faithful c) (v : Makes c g) (hp : 1 ≤ p)
    (R : Input) (U : Proxy.M 7) (hu : Uᴴ*U=1) (hd : U.det=1)
    (hin : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Tracks p (Serial.compile g p (packet R)) R U := by
  let i : Sizes := ((packet R).length,⟨p,hp⟩)
  let x : Sample i := ⟨R,packed_input R,U,⟨hu,hd⟩,hin⟩
  refine ⟨⟨i,x⟩,rfl,rfl,rfl,?_,correct ⟨i,x⟩ U hin⟩
  rw [compile_eq v]
  exact (h.implementation i).2 x

theorem verified_run (h : Faithful c) (v : Makes c g) (hp : 1 ≤ p)
    (R : Input) (U : Proxy.M 7) (hu : Uᴴ*U=1) (hd : U.det=1)
    (hin : ‖asMatrix R-U‖ ≤ 1/2^(p+37)) :
    Verified p (Serial.compile g p (packet R)) R U :=
  tracks_verified (exact_run h v hp R U hu hd hin)

end SU8.EndToEnd
