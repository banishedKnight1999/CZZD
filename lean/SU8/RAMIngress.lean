import SU8.RAMLayout
import SU8.BitAlgorithm

/-! Starting at the first input bit, compute both dimensions, assemble the register
bus and preserve the original precision prefix for output. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p₀ q₀ : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j p : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

open WireFormat (binary binary_length leader leader_length)
open Serial (packNat packQ qlength pack_length)

open Reply (Input)
open Serial (entries packet)
open UniformCompiler (registers keyAt)
open Algorithm (request)

def readyFrame (p : ℕ) (a : Data) := Data.node (.node (number p) (string (leader p))) a

def counters := pair (seq right left) (seq (seq right right) left)
def totalSize := seq (pair left (seq right left)) plus
def loadRows := seq (pair left (pair (seq right left)
  (seq (seq (seq right right) right) parseAll))) storeRows
def readInput := seq parsePrefix (share (seq (seq right right) sizeOfWord)
  (pair counters (pair totalSize loadRows)))

def counted (p : ℕ) (R : Input) :=
  Data.node (number (packet R).length) (leadData p (packet R))

theorem counters_exec (p : ℕ) (R : Input) :
    Exec Γ counters (counted p R) (.node (number p) (string (leader p))) 9 :=
  Exec.snd.first.pair Exec.snd.second.first

theorem totalSize_exec (p : ℕ) (R : Input) (h : (packet R).length+p+2 ≤ B) :
    Exec Γ totalSize (counted p R) (number ((packet R).length+p)) (400*width B) := by
  refine ((Exec.fst.pair Exec.snd.first).seq (add_num _ _)).pad ?_
  have := width_mono (by omega : (packet R).length ≤ B)
  have := width_mono (by omega : p ≤ B)
  have := width_pos B
  omega

theorem loadRows_exec (p : ℕ) (R : Input) (h : (packet R).length+p+386 ≤ B) :
    Exec Γ loadRows (counted p R) (vector (indexed (values p R))) (471000*ceiling B) ∧
      Stored B B (vector (indexed (values p R))) (registers (packet R).length p R) := by
  have s := values_small p R (by omega : (packet R).length+p+2 ≤ B)
  have d := values_length p R
  have k : (values p R).length ≤ B := by omega
  have t := storeRows_exec (Γ:=Γ) _ s k d.le
  have u := parseAll_exec (Γ:=Γ) (entries R)
  change Exec Γ parseAll (string (packet R)) _ (80*(packet R).length+4) at u
  constructor
  · refine ((Exec.fst.pair (Exec.snd.first.pair
      (Exec.snd.second.second.seq u))).seq t).pad ?_
    have := ceiling_pos B;omega
  rw [← values_match]
  exact s.record.pad k

theorem readInput_exec (hp : 1 ≤ p) (R : Input) (h : (packet R).length+p+386 ≤ B) :
    ∃ a, Exec Γ readInput (string (request p R))
        (readyFrame p (.node (number ((packet R).length+p)) a)) (473000*ceiling B) ∧
      Stored B B a (registers (packet R).length p R) := by
  obtain ⟨u,v⟩ := loadRows_exec (Γ:=Γ) p R h
  have d := (counters_exec (Γ:=Γ) p R).pair
    ((totalSize_exec p R (by omega : (packet R).length+p+2 ≤ B)).pair u)
  have k := sizeOfWord_exec (Γ:=Γ) (packet R) (by omega : (packet R).length ≤ B)
  refine ⟨_,((parsePrefix_exec hp _).seq ((Exec.snd.second.seq k).share d)).pad ?_,v⟩
  have := ceiling_pos B
  have := ceiling_width B
  have t : width B * (packet R).length ≤ ceiling B :=
    Nat.mul_le_mul_left _ (by omega : (packet R).length ≤ B+1)
  rw [mul_assoc 320];omega

end SU8.RAM
