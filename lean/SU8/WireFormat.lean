import SU8.SignedSequence
import SU8.PrecisionPrefix
import SU8.FieldPacking

/-! A precision prefix, one sign, and the 63 signed fields.
The decoder consumes exactly one message from a stream. -/
open SU8.Encoding
noncomputable section
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def write (w : Code p) :=
  leader p ++ (w.1 :: sequence (fields w.2))

def size (p : ℕ) := 63*p + 569 + 2*Nat.log 2 p

theorem write_length (w : Code p) : (write w).length = size p := by
  simp only [write,size,List.length_append,List.length_cons,sequence_length,leader_length]
  omega

abbrev Message := (p : ℕ) × Code p

def restore (p : ℕ) (s : Bool) (a : Fin 63 → ℤ) : Option Message :=
  if h : ∀ i, -radius p ≤ a i ∧ a i ≤ radius p then
    some ⟨p,s,fill (fun i => ⟨a i,h i⟩)⟩
  else none

theorem restore_fields (w : Code p) :
    restore p w.1 (fun i => (fields w.2 i).val) = some ⟨p,w⟩ := by
  have h : ∀ i, -radius p ≤ (fields w.2 i).val ∧ (fields w.2 i).val ≤ radius p :=
    fun i => (fields w.2 i).property
  rw [restore,dif_pos h]
  change some (⟨p,w.1,fill (fields w.2)⟩:Message) = _
  rw [fill_fields]

def read (b : List Bool) : Option Message × List Bool :=
  let (p,t) := parseLeader b
  match t with
  | [] => (none,[])
  | s :: u =>
    let (v,r) := scan p 63 u
    (restore p s v,r)

theorem read_write (hp : 1 ≤ p) (w : Code p) (b : List Bool) :
    read (write w ++ b) = (some ⟨p,w⟩,b) := by
  unfold write read
  rw [List.append_assoc,read_leader hp,List.cons_append]
  simp only [scan_sequence,restore_fields]

theorem prefix_free {q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (w : Code p) (v : Code q) (b c : List Bool) (h : write w ++ b = write v ++ c) :
    (⟨p,w⟩:Message) = ⟨q,v⟩ ∧ b = c := by
  have e := congrArg read h
  rw [read_write hp,read_write hq] at e
  exact ⟨Option.some.inj (congrArg Prod.fst e),congrArg Prod.snd e⟩

end SU8.WireFormat
