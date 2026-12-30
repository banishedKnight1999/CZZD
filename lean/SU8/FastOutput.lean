import SU8.CertifiedBits

/-! One fixed list of output wires for each public input shape.
The declared gate bound includes the integer check and the certificate
numerator. Its denominator is determined by the precision alone. -/
open SU8.SignTable SU8.Circuit
open scoped Matrix.L2OpNorm ComplexConjugate
noncomputable section
namespace SU8.OutputCost
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1100

open SU8.CompilerRun SU8.Emission SU8.Encoding SU8.PhysicalAudit
open SU8.Rounding hiding digits
open SU8.Budget SU8.Reconstruct
open scoped Classical
variable {m n : ℕ}
open SU8.BitNetwork SU8.WireFormat SU8.BitCost

def wordBits (d : Samples) := write (result d)
def evidence (d : Samples) := binary 44 (report d)

theorem evidence_decodes (d : Samples) :
    (unsigned (evidence d) : ℚ)/2^(digits d+44) = certificate d := by
  rw [evidence,unsigned_binary _ _ (report_small d),report_value]

theorem receives {i : Sizes} {s : Bank (Sample i)} (h : Feeds s (combined i)) :
    Present s (fun x => wordBits ⟨i,x⟩) ∧ Present s (fun x => evidence ⟨i,x⟩) := by
  exact ⟨read_outputs (w:=result) (i:=i) (join.mp h).1,
    binary_access 44 (a:=fun x => report ⟨i,x⟩) (word.mp (join.mp h).2)⟩

def Cost (i : Sizes) (n : ℕ) :=
  ∃ s, Run (inputWires i) n s ∧ Present s (fun x => wordBits ⟨i,x⟩) ∧
    Present s (fun x => evidence ⟨i,x⟩)

theorem Cost.pad {i : Sizes} {m n : ℕ} (h : Cost i m) (e : m ≤ n) : Cost i n := by
  obtain ⟨s,t,f⟩ := h
  exact ⟨s,t.pad e,f⟩

theorem total_cost :
    ∃ C e, ∀ i : Sizes, Cost i (fast C e (i.1+i.2.val)) := by
  obtain ⟨f,⟨C,e,t⟩,h⟩ := after_rounding combined_cost
  refine ⟨C,e,fun i => ?_⟩
  obtain ⟨s,u,d⟩ := h i _ (Feeds.refl _)
  exact ⟨s,u.pad (t _ (original.pos i)),receives d⟩

theorem short_input (D : ℕ) :
    ∃ C e, ∀ i : Sizes, i.1 ≤ D*i.2.val → Cost i (fast C e i.2.val) := by
  obtain ⟨C,e,h⟩ := total_cost
  refine ⟨C*(D+1)*(Nat.log 2 (D+1)+2)^e,e,fun i a => (h i).pad ?_⟩
  have b : i.1+i.2.val ≤ (D+1)*i.2.val := by rw [add_mul,one_mul];omega
  exact (fast_mono C e b).trans (fast_scale _ _ (by omega) i.2.property)

end SU8.OutputCost
