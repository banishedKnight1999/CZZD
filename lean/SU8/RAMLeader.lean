import SU8.RAMStream

/-! The self-delimiting precision is returned in two forms, the binary number for
arithmetic and the original prefix for the emitted circuit. -/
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
def leadData (p : ℕ) (b : Word) := Data.node (number p) (.node (string (leader p)) (string b))
def countPart := seq (pair left (literal [true])) append
def prefixPart := seq (pair (seq right left) (pair (lit true) (seq left reverse))) append
def parsePrefix := seq takeMarked (pair countPart (pair prefixPart (seq right right)))

theorem read_high (w : Word) : IndexBits.read (w++[true]) = 2^w.length + IndexBits.read w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.cons_append,List.length_cons,IndexBits.read,ih,IndexBits.read,pow_succ]
    omega

theorem countPart_exec (w v : Word) :
    Exec Γ countPart (tailsOf w v) (string (w.reverse++[true])) (16*w.length+12) := by
  refine ((Exec.fst.pair (literal_exec [true])).seq (append_exec _ _)).pad ?_
  rw [List.length_reverse,List.length_cons,List.length_nil]
  omega

theorem prefixPart_exec (w v : Word) :
    Exec Γ prefixPart (tailsOf w v) (string (marked w)) (32*w.length+24) := by
  have e := reverse_exec (Γ:=Γ) w.reverse
  rw [List.reverse_reverse,List.length_reverse] at e
  refine ((Exec.snd.first.pair ((Exec.lit true).pair e.toLeft)).seq
    (append_exec _ (true::w))).pad ?_
  rw [List.length_replicate];omega

def low (p : ℕ) := binary (Nat.log 2 p) (p-2^(Nat.log 2 p))

theorem leader_eq (p : ℕ) : marked (low p) = leader p := by
  simp only [marked,low,binary_length,leader]

theorem precision_number (hp : 1 ≤ p) : string ((low p).reverse++[true]) = number p := by
  have t := Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ] at d
  have l : p-2^Nat.log 2 p < 2^Nat.log 2 p := by omega
  apply data_eq
  have e : IndexBits.read ((low p).reverse++[true]) = p := by
    rw [read_high,List.length_reverse,IndexBits.read_reverse,List.reverse_reverse,low,
      binary_length,WireFormat.unsigned_binary _ _ l,Nat.add_sub_of_le t]
  refine ⟨e,Or.inr ?_⟩
  rw [e,List.length_append,List.length_cons,List.length_nil,List.length_reverse,low,
    binary_length,Nat.add_sub_cancel]
  exact t

theorem parsePrefix_exec (hp : 1 ≤ p) (v : Word) :
    Exec Γ parsePrefix (string (leader p ++ v)) (leadData p v) (100*(p+1)) := by
  have k := (takeMarked_exec (Γ:=Γ) (low p) v).seq ((countPart_exec _ _).pair
    ((prefixPart_exec _ _).pair Exec.snd.second))
  rw [precision_number hp,leader_eq] at k
  exact k.pad (by rw [low,binary_length];have := Nat.log_le_self 2 p;omega)

end SU8.RAM
