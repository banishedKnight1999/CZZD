import SU8.RAMReply

/-! The output width depends only on the requested precision. Every field is read in
low-bit order, padded if needed and reversed for serialization. -/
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
def readChunk (j : ℕ) (l : Cmd) := seq (pair l
  (pair (pair (literal (IndexBits.code j)) nil) right)) (seq copyOp reverse)

theorem Stored.chunk (h : Stored B B a f) (hj : j ≤ B) (hn : n ≤ B)
    (l : Exec Γ p₀ (readyFrame p a) (number n) (600*width B)) :
    Exec Γ (readChunk j p₀) (readyFrame p a) (string (binary n (f j))) (24000*ceiling B) := by
  have d := h.copy (Γ:=Γ) j 0 hn
  rw [pow_zero,Nat.div_one] at d
  have u := reverse_exec (Γ:=Γ) (bits n (f j))
  rw [bits_length] at u
  have e := (number_lit (Γ:=Γ) (a:=readyFrame p a) j).pair Exec.nil
  rw [← number_zero] at e
  refine ((l.pair (e.pair Exec.snd)).seq (d.seq u)).pad ?_
  have := ceiling_pos B
  have := ceiling_width B
  have := width_mono hj
  have k : allot B (n+1) ≤ ceiling B := allot_mono (by omega)
  rw [show width 0 = 1 by simp [width]]
  omega

def fieldLen := seq (pair (seq left left) (literal (IndexBits.code 9))) plus

theorem fieldLen_exec (a : Data) (hp : p+9 ≤ B) :
    Exec Γ fieldLen (readyFrame p a) (number (p+9)) (600*width B) := by
  refine ((Exec.fst.first.pair (number_lit 9)).seq (add_num p 9)).pad ?_
  have := width_mono (by omega : p ≤ B)
  have := width_mono (by omega : 9 ≤ B)
  have := width_pos B
  omega

def writeChunks : ℕ → ℕ → Cmd
  | 0,_ => nil
  | n+1,j => seq (pair (readChunk j fieldLen) (writeChunks n (j+1))) append

theorem Stored.chunks (h : Stored B B a f) (hp : p+9 ≤ B) (n j : ℕ) (e : j+n ≤ B) :
    Exec Γ (writeChunks n j) (readyFrame p a) (string (blocks p f n j))
      ((25000*ceiling B)*n+1) := by
  induction n generalizing j with
  | zero => exact Exec.nil
  | succ n ih =>
    rw [writeChunks,blocks,Nat.mul_succ]
    refine (((h.chunk (j:=j) (by omega) hp (fieldLen_exec a hp)).pair
      (ih (j+1) (by omega))).seq (append_exec _ _)).pad ?_
    rw [binary_length];have := ceiling_pos B;omega

def writeMessage := seq (pair (seq left right)
  (pair (seq (readChunk 0 (literal (IndexBits.code 1))) left) (writeChunks 63 2))) append
def writeReply := pair writeMessage (readChunk 1 (literal (IndexBits.code 44)))

theorem Stored.reply (h : Stored B B a f) (hp : p+65 ≤ B) :
    Exec Γ writeReply (readyFrame p a)
      (.node (string (replyWords p f).1) (string (replyWords p f).2)) (1700000*ceiling B) := by
  have d (i : ℕ) (hi : i ≤ B) : Exec Γ (literal (IndexBits.code i)) (readyFrame p a)
      (number i) (600*width B) :=
    (number_lit _).pad (by have := width_mono hi;have := width_pos B;omega)
  have sign := (h.chunk (j:=0) (by omega) (by omega : 1 ≤ B) (d _ (by omega))).first
  have g := sign.pair (h.chunks (p:=p) (by omega) 63 2 (by omega))
  have v := h.chunk (j:=1) (by omega) (by omega : 44 ≤ B) (d _ (by omega))
  refine (((Exec.fst.second.pair g).seq
    (append_exec (leader p) ((f 0).testBit 0 :: blocks p f 63 2))).pair v).pad ?_
  rw [leader_length];have := Nat.log_le_self 2 p;have := ceiling_pos B
  omega

end SU8.RAM
