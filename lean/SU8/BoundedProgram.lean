import SU8.FinitePorts
import SU8.ReadPins

/-! A finite machine for each input length and precision. The program reads the
input and writes every bit of the output and its certificate. -/
open SU8.BitNetwork
namespace SU8.Net
set_option maxHeartbeats 850000
variable {P I : Type}
open SU8.Circuit SU8.OutputCost SU8.BitCost SU8.CompilerRun
def Implements (i : Sizes) (m : Machine (Address i.1)) :=
  m.valid ∧ ∀ x : Sample i, m.exec (ports x.val) = (wordBits ⟨i,x⟩,evidence ⟨i,x⟩)

theorem programs :
    ∃ C e : ℕ, ∀ i : Sizes, ∃ m : Machine (Address i.1), Implements i m ∧
      m.ticks ≤ fast C e (i.1+i.2.val) := by
  obtain ⟨c,f,h⟩ := total_cost
  have q : Quasi (fun n => fast c f n) := ⟨c,f,fun _ _ => le_rfl⟩
  obtain ⟨C,e,v⟩ := q.add (Quasi.linear 678)
  refine ⟨C,e,fun i => ?_⟩
  have g : ∀ x : Sample i, (wordBits ⟨i,x⟩).length + (evidence ⟨i,x⟩).length
        ≤ 678 * (i.1+i.2.val) := by
    intro x
    rw [wordBits,WireFormat.write_length,evidence,WireFormat.binary_length]
    change 63*i.2.val+569+2*Nat.log 2 i.2.val+44 ≤ _
    have hp := i.2.property
    have hl := Nat.log_le_self 2 i.2.val
    omega
  obtain ⟨m,a,b,d⟩ := compile_pins (raw_access i) (h i) g
  exact ⟨m,⟨a,d⟩,b.trans (v _ (original.pos i))⟩

end SU8.Net
