import SU8.ReifyTape
import SU8.DataStage

/-! Only three bounded words per rational entry component can be read. Higher wires
are replaced by literals. -/
open SU8.BitNetwork
namespace SU8.Net
set_option maxHeartbeats 850000
variable {P I : Type}
open SU8.Circuit SU8.Reply

abbrev Address (L : ℕ) := Fin 8 × Fin 8 × Bool × Fin 3 × Fin (L+1)

def ports {L : ℕ} (R : Input) : Address L → Bool
  | (j,k,b,s,d) => (component (if b then (R j k).2 else (R j k).1) s).testBit d.val

theorem component_bound {L : ℕ} {q : ℚ} (h : PaperInput.fits L q) (k : Fin 3) :
    component q k ≤ 2^L := by
  have ha := abs_le.mp h.1
  unfold component
  split
  · apply Int.toNat_le.mpr
    simpa using ha.2
  split
  · apply Int.toNat_le.mpr
    push_cast
    exact neg_le.mp ha.1
  exact_mod_cast h.2

theorem locate {I : Type} {q : I → ℚ} {f : Wire I} (e : f ∈ readWires q) :
    ∃ s k, f = fun x => (component (q x) s).testBit k := by
  rcases e with ((⟨k,rfl⟩|⟨k,rfl⟩)|⟨k,rfl⟩)
  · exact ⟨0,k,rfl⟩
  · exact ⟨1,k,rfl⟩
  exact ⟨2,k,rfl⟩

theorem raw_access (i : Sizes) :
    InPlace (P:=Address i.1) (fun x : Sample i => ports x.val) (inputWires i) [] := by
  rintro f ⟨j,k,e⟩
  obtain ⟨b,s,d,h⟩ : ∃ (b : Bool) (s : Fin 3) (d : ℕ),
      f = fun x : Sample i =>
        (component (if b then (x.val j k).2 else (x.val j k).1) s).testBit d := by
    rcases e with e|e
    · exact ⟨false,locate e⟩
    exact ⟨true,locate e⟩
  rw [h]
  by_cases a : d < i.1+1
  · exact ⟨.port (j,k,b,s,⟨d,a⟩),trivial,fun _ => rfl⟩
  refine ⟨.lit false,trivial,fun x => Eq.symm ?_⟩
  apply Nat.testBit_lt_two_pow
  have hq := x.property.1 j k
  apply lt_of_le_of_lt (component_bound (L:=i.1) (by split;exact hq.2;exact hq.1) s)
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end SU8.Net
