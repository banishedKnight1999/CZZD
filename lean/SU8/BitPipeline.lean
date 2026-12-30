import SU8.BitUnload
import SU8.RAMCompiler

/-! Loading, executing and writing a reply are one bit program. The bound uses the
bit lengths of the input and every dynamically allocated address. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code
variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

open RAM (Heap Holds Keeps Data Cmd)
variable {heap nxt : Heap} {A C : Data} {l h e : ℕ}

variable {P Q R : Cmd} {G : List Cmd} {X Y Z : Data}

def binary (p : Cmd) := loadInput ▷ₛ lower p ▷ₛ report

def Returns (p : Code) (w : Word) (v : Word × Word) (m : ℕ) :=
  ∃ a, Exec [] p (start w) a m ∧ a.ports = answer v.1 v.2

def fee (B : ℕ) := 1024*credit B*(B+1)

theorem binary_exec {v : Word × Word} (h : RAM.Returns P w v m)
    (d : w.length+1+m ≤ B) : Returns (binary P) w v (fee B) := by
  obtain ⟨k,o,g⟩ := h
  have i := (RAM.load_spec w).1
  obtain ⟨z,t,y,_,q,r,l,e⟩ := simulate o (RAM.load_spec w).2.2
    (input_model w) (by omega : (RAM.load w).1.size+k ≤ B)
  have a := loadInput_exec (Γ:=[]) w (by omega : w.length+1 ≤ B)
  have b := e [] (io [])
  have c := report_exec (Γ:=[]) r q (by omega : z.size ≤ B)
  refine ⟨_,(a.seq (b.seq c)).pad ?_,rfl⟩
  have := Nat.mul_le_mul_left (credit B) d
  have := Nat.mul_le_mul_left (credit B) g
  have := width_credit B
  simp only [fee,mul_assoc,mul_add,mul_one] at *
  omega

open Generator (GeneratorPair Makes)
open Serial (Paid packet)
open Algorithm (request)

def codeFor (g : GeneratorPair) := binary (RAM.program g)

def space (g : GeneratorPair) (c L p : ℕ) :=
  2*(L+p)+2+RAM.ticks g c L p

def bitCost (g : GeneratorPair) (c L p : ℕ) := fee (space g c L p)

theorem bit_exec (g : GeneratorPair) :
    ∃ c : ℕ, ∀ {p : ℕ}, 1 ≤ p → ∀ R : Reply.Input,
      Returns (codeFor g) (request p R) (Algorithm.compiler g (request p R))
        (bitCost g c (packet R).length p) := by
  obtain ⟨c,d⟩ := RAM.program_exec g
  refine ⟨c,?_⟩
  intro p hp R
  refine binary_exec (d hp R) ?_
  rw [Algorithm.length,space]
  have := Nat.log_le_self 2 p
  omega

theorem fee_bound (B : ℕ) :
    fee B ≤ 4096 * (width B*(width B*(B+1))) := by
  have k : width B + 1 ≤ 2*width B := by have := width_pos B;omega
  refine (Nat.mul_le_mul_right (B+1)
    (Nat.mul_le_mul_left 1024 (Nat.mul_le_mul k k))).trans_eq ?_
  ring

theorem paid {c : UniformCompiler.TwoPass} {g : GeneratorPair} (v : Makes c g) (A : ℕ) :
    Paid (bitCost g A) := by
  have t : Paid (space g A) :=
    ((Paid.sum.scale 2).add (Paid.const 2)).add (RAM.ticks_paid v A)
  exact ((t.address (t.address (t.add (Paid.const 1)))).scale 4096).mono
    fun _ _ _ => fee_bound _

end SU8.BitRAM
