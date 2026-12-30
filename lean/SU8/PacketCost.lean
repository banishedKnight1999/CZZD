import SU8.ProjectionCost

/-! All 63 fields are computed by the same bounded-integer
construction. Four triples, thirteen pairs and twenty-five singletons
are grouped here by their respective gate types. -/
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
open SU8.Word

theorem full_cost {x : Samples → Full} (h : Ok live x) :
    Ok live (fun d => fullEquiv (x d)) := by
  apply Ok.subtype
  apply Ok.array
  intro j
  fin_cases j
  · exact h.val.fst.re.ok
  · exact h.val.snd.im.ok
  · exact h.val.snd.re.ok
  · exact h.val.fst.im.ok

theorem red_cost {x : Samples → Reduced} (h : Ok live x) :
    Ok live (fun d => reducedEquiv (x d)) := by
  apply Ok.subtype
  apply Ok.array
  intro j
  fin_cases j
  · exact h.val.fst
  · exact h.val.snd.im.ok
  · exact h.val.snd.re.ok

theorem phase_cost {x : Samples → Circle} (h : Ok live x) :
    Ok live (fun d => circleEquiv (x d)) := by
  apply Ok.subtype
  apply Ok.array
  intro j
  fin_cases j
  · exact h.val.re.ok
  · exact h.val.im.ok

def Chunk (a : (d : Samples) → Block (digits d) n) :=
  ∀ j : Fin n, Integer (fun d => (a d j).val)

theorem full_chunk {x : Samples → Full} (h : Ok live x) :
    Chunk (fun d => dFull (digits d) (x d)) := digit_cost (full_cost h)
theorem red_chunk {x : Samples → Reduced} (h : Ok live x) :
    Chunk (fun d => dRed (digits d) (x d)) := digit_cost (red_cost h)
theorem angle_chunk {x : Samples → Circle} (h : Ok live x) :
    Chunk (fun d => dCircle (digits d) (x d)) := digit_cost (phase_cost h)

structure Packed (w : (d : Samples) → Packets (digits d)) : Prop where
  full : ∀ i, Chunk (fun d => (w d).1 i)
  two : ∀ i, Chunk (fun d => (w d).2.1 i)
  three : ∀ i, Chunk (fun d => (w d).2.2.1 i)
  angles : ∀ i, Chunk (fun d => (w d).2.2.2.1 i)
  p12 : ∀ i, Chunk (fun d => (w d).2.2.2.2.1 i)
  p13 : ∀ i, Chunk (fun d => (w d).2.2.2.2.2.1 i)
  p23 : ∀ i, Chunk (fun d => (w d).2.2.2.2.2.2 i)

theorem packed_cost {g : Samples → QIS63} (h : Computed g) :
    Packed (fun d => packets (digits d) (g d)) := by
  refine ⟨?_,fun i => red_chunk (h.v2.entry i),fun i => red_chunk (h.v3.entry i),
    ?_,fun i => angle_chunk (h.p12.entry i),fun i => angle_chunk (h.p13.entry i),
    fun i => angle_chunk (h.p23.entry i)⟩
  · intro i
    fin_cases i
    · exact full_chunk h.in1
    · exact full_chunk h.mid3
    · exact full_chunk h.out2
    · exact full_chunk h.out3
  intro i
  fin_cases i
  · exact angle_chunk h.outY
  · exact angle_chunk h.outZ
  · exact angle_chunk h.y6
  · exact angle_chunk h.y7

end SU8.OutputCost
