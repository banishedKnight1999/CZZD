import SU8.IndexMachine
import SU8.RawFields

/-! A fixed translation of the generator's expressions stores literals and evaluates
each register expression as a binary string. Both the value and the charge are
preserved. -/
open SU8.Generator
namespace SU8.IndexBits
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {a b d t : Digits} {k n x y : ℕ} {i j : Bool}
theorem read_reverse (a : Digits) : read a = WireFormat.unsigned a.reverse := by
  induction a with
  | nil => rfl
  | cons b t ih =>
    rw [read,ih,List.reverse_cons,WireFormat.unsigned,WireFormat.unsigned,
      List.foldl_append,List.foldl_cons,List.foldl_nil,add_comm]

def code (n : ℕ) := store (Serial.bits (width n) n)

theorem code_spec (n : ℕ) : Holds n (code n) := by
  refine ⟨?_,canonical _⟩
  rw [code,read_store,read_reverse]
  exact WireFormat.unsigned_binary _ _ (width_lt n)

variable {K : Type}

inductive Term (K : Type)
  | lit (a : Digits)
  | reg (k : K)
  | bin (o : Arith) (a b : Term K)

def translate : Ix K → Term K
  | .lit x => .lit (code x)
  | .reg k => .reg k
  | .bin o x y => .bin o (translate x) (translate y)

def run (r : K → Digits) : Term K → Output
  | .lit x => ⟨x,x.length+1⟩
  | .reg k => ⟨r k,(r k).length+1⟩
  | .bin o x y =>
    let a := run r x
    let b := run r y
    let z := apply o a.value b.value
    ⟨z.value,a.steps+b.steps+z.steps⟩

theorem run_spec (r : K → ℕ) (s : K → Digits) (h : ∀ k, Holds (r k) (s k))
    (i : Ix K) :
    Holds (i.eval r) (run s (translate i)).value ∧
    (run s (translate i)).steps ≤ i.cost r := by
  induction i with
  | lit x => exact ⟨code_spec _,Nat.add_le_add_right (code_spec x).short _⟩
  | reg k => exact ⟨h k,Nat.add_le_add_right (h k).short _⟩
  | bin o a b m n =>
    exact ⟨apply_spec o m.1 n.1,Nat.add_le_add (Nat.add_le_add m.2 n.2)
      (apply_cost o m.1 n.1)⟩

theorem run_index (r : K → ℕ) (x : Ix K) :
    read (run (code ∘ r) (translate x)).value = x.eval r ∧
      (run (code ∘ r) (translate x)).steps ≤ x.cost r := by
  have t := run_spec r (code ∘ r) (fun _ => code_spec _) x
  exact ⟨t.1.1,t.2⟩

end SU8.IndexBits
