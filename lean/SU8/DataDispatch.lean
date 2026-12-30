import SU8.DataSelector
import SU8.DataCompute

/-! All eight instruction formats produce a single bounded row and return zero in
every unused lane. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

open IndexBits (add add_size add_value subtract subtract_spec)

def action : Tag → Cmd
  | .copy => copyOp
  | .lit => setWord
  | .up => shiftWord
  | .plus => sumWord
  | .minus => diffWord
  | .cmp => cmpWord
  | .choose => selectWord
  | .lut T => tableWord T

theorem single_digit (i : Bool) : IndexBits.read [i] = i.toNat := by simp [IndexBits.read]

theorem Stored.action (h : Stored B B a f) (o : Tag) (n y : ℕ) (hx : width x ≤ B)
    (he : (o.op n x y).fee ≤ B) :
    ∃ w : Word, Exec Γ (RAM.action o) (args n x y a) (string w)
        (50000*allot B ((o.op n x y).fee+width x+width y+1)) ∧
      w.length ≤ (o.op n x y).fee ∧ IndexBits.read w = (o.op n x y).eval f := by
  have cost (m k : ℕ) (hk : k ≤ m+width x) :
      50000*allot B k ≤ 50000*allot B (m+width x+width y+1) :=
    Nat.mul_le_mul_left _ (allot_mono (by omega))
  cases o <;> simp only [RAM.action,Tag.op,UnitOp.fee,UnitOp.eval] at he ⊢
  case copy =>
    refine ⟨_,(h.copy x y (by omega : n ≤ B)).pad ?_,by rw [bits_length];omega,read_bits _ _⟩
    have := cost (n+1) (n+1) (by omega)
    have := allot_min B (n+1+width x+width y+1)
    omega
  case lit =>
    refine ⟨_,(setWord_exec a y (by omega : n ≤ B) hx).pad ?_,by rw [bits_length];omega,read_bits _ _⟩
    have := cost (n+1) (n+width x+1) (by omega)
    omega
  case up =>
    refine ⟨_,(h.shiftWord x y (by omega : n ≤ B)).pad ?_,?_,?_⟩
    · have := cost (n+x+1) (n+x+width x+1) (by omega)
      omega
    · rw [List.length_append,List.length_replicate,bits_length];omega
    · rw [read_shift,read_bits]
  case plus =>
    refine ⟨_,(h.sumWord x y (by omega : n ≤ B)).pad (cost _ _ (by omega)),?_,?_⟩
    · refine (add_size _ _).trans ?_
      rw [bits_length,bits_length];omega
    · rw [add_value,read_bits,read_bits]
  case minus =>
    refine ⟨_,(h.diffWord x y (by omega : n ≤ B)).pad (cost _ _ (by omega)),?_,?_⟩
    · refine (diff_short _ _).trans ?_
      rw [bits_length,bits_length];omega
    · rw [(subtract_spec _ _).1.1,read_bits,read_bits]
  case cmp =>
    exact ⟨_,(h.cmpWord x y (by omega : n ≤ B)).pad (cost _ _ (by omega)),
      by simp only [List.length_cons,List.length_nil];omega,single_digit _⟩
  case choose =>
    refine ⟨_,(h.selectWord x y (by omega : n ≤ B)).pad ?_,by rw [bits_length];omega,?_⟩
    · have := cost (5*(n+1)) (n+1) (by omega)
      omega
    · rw [read_bits,apply_ite (cut n)]
  case lut T =>
    refine ⟨_,(h.tableWord n x y T).pad ?_,by simp,single_digit _⟩
    have := allot_base B (2+width x+width y)
    omega

def oneRow := seq beginVector (seq (pair src nil) prepend)

theorem oneRow_exec (w : Word) (hw : w.length ≤ B) :
    Exec Γ oneRow (string w) (vector [row w]) (1600*allot B (w.length+1)) := by
  refine ((row_short w hw).seq ((Exec.src.pair Exec.nil).seq (prepend_exec [] (row w)))).pad ?_
  have := allot_min B (w.length+1)
  rw [List.length_nil,show width 0 = 1 by simp [width]]
  omega

def atomCode (o : Tag) := seq (action o) oneRow

theorem Stored.atom (h : Stored B B a f) (o : Tag) (n y : ℕ) (hx : width x ≤ B)
    (he : (o.op n x y).fee ≤ B) :
    ∃ b, Exec Γ (atomCode o) (args n x y a) b
      (52000*allot B ((o.op n x y).fee+width x+width y+1)) ∧
      Stored B (o.op n x y).fee b (Board.pack ((o.op n x y).eval f)) := by
  obtain ⟨w,t,hw,r⟩ := h.action (Γ:=Γ) o n y hx he
  refine ⟨_,(t.seq (oneRow_exec w (hw.trans he))).pad ?_,
    (Stored.single ⟨w,hw.trans he,r,rfl⟩).pad ?_⟩
  · have := allot_mono (B:=B) (by omega : w.length+1 ≤ (o.op n x y).fee+width x+width y+1)
    have := allot_min B (w.length+1)
    omega
  · cases o <;> simp only [Tag.op,UnitOp.fee] <;> omega

end SU8.RAM
