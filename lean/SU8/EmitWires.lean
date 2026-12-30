import SU8.SlotCost
import SU8.WireFormat

/-! The order of the output wires is fixed before the input
matrix arrives. Reading them gives the exact serialized word. -/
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
open SU8.BitNetwork SU8.WireFormat

variable {I : Type} {s : Bank I} {a b : I → List Bool}

def Present (s : Bank I) (f : I → List Bool) :=
  ∃ w : List (Wire I), (∀ u ∈ w, Has s u) ∧ ∀ x, w.map (fun u => u x) = f x

theorem Present.const (s : Bank I) (l : List Bool) : Present s (fun _ => l) := by
  refine ⟨l.map (fun b _ => b),?_,?_⟩
  · intro u h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact constant _ b
  intro x
  simp [Function.comp_def]

theorem Present.append (g : Present s a) (h : Present s b) :
    Present s (fun x => a x ++ b x) := by
  obtain ⟨v,hv,ev⟩ := g
  obtain ⟨w,hw,ew⟩ := h
  exact ⟨v++w,fun u m => (List.mem_append.mp m).elim (hv u) (hw u),
    by intro x;rw [List.map_append,ev,ew]⟩

theorem Present.prepend {z : Wire I} (h : Has s z) (g : Present s a) :
    Present s (fun x => z x :: a x) := by
  obtain ⟨v,hv,ev⟩ := g
  refine ⟨z::v,?_,by intro x;rw [List.map_cons,ev]⟩
  intro u m
  rcases List.mem_cons.mp m with rfl|k
  · exact h
  exact hv u k

theorem binary_access (k : ℕ) {a : I → ℕ} (h : Word s a) :
    Present s (fun x => binary k (a x)) := by
  refine ⟨(List.ofFn (fun i : Fin k => SU8.BitNetwork.Bit a i.val)).reverse,?_,?_⟩
  · intro u m
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp m)
    exact h j.val
  intro x
  simp only [List.map_reverse,List.map_ofFn,binary]
  rfl

variable {p : ℕ}

theorem sequence_access {f : I → Fin n → Digit p}
    (h : ∀ j, Word s (fun x => twos (f x j))) :
    Present s (fun x => sequence (f x)) := by
  induction n with
  | zero => exact Present.const s []
  | succ n ih =>
    exact (binary_access (p+9) (h 0)).append (ih (f:=fun x j => f x j.succ) (fun j => h j.succ))

theorem emit {w : I → Code p}
    (h : Has s (fun x => (w x).1))
    (f : ∀ i, Word s (fun x => twos (fields (w x).2 i))) :
    Present s (fun x => write (w x)) :=
  (Present.const s (leader p)).append (Present.prepend h
    (sequence_access (f:=fun x => fields (w x).2) f))

end SU8.OutputCost
