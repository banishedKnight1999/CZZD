import SU8.RAMChunk
import SU8.RAMTranslation

/-! A single finite program for a generator pair. It reads a self-delimiting
request, runs both translated stages and writes precisely the two output strings of
the binary compiler. -/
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
open Serial (stages)
open Algorithm (request)

def process (g : GeneratorPair) :=
  pair left (seq (pair (seq left left) (seq right (direct g.read))) (direct g.core))

def program (g : GeneratorPair) :=
  seq readInput (seq (process g) writeReply)

def capacity (g : GeneratorPair) (L p : ℕ) := L+p+386+weight (stages g L p)

theorem process_exec (g : GeneratorPair) :
    ∃ C : ℕ, ∀ {Γ : List Cmd} {B p : ℕ} (R : Input) {a},
      capacity g (packet R).length p ≤ B →
      Stored B B a (registers (packet R).length p R) →
      ∃ b, Exec Γ (process g) (readyFrame p (.node (number ((packet R).length+p)) a))
        (readyFrame p b) (C*ceiling B) ∧ Stored B B b (finalBus g p R) := by
  obtain ⟨A,e⟩ := direct_exec g.read
  obtain ⟨K,d⟩ := direct_exec g.core
  refine ⟨A+K+10,?_⟩
  intro Γ B p R a h b
  have l := h
  rw [capacity,stages,weight_pipe] at l
  let D := (A+K+10)*width B
  have a' : A*width B ≤ D := Nat.mul_le_mul_right _ (by omega : A ≤ A+K+10)
  have k' : K*width B ≤ D := Nat.mul_le_mul_right _ (by omega : K ≤ A+K+10)
  have i : 10 ≤ D := by have := major (show (A+K+10)*width B ≤ D from le_rfl);omega
  obtain ⟨v,t,r⟩ := e (Γ:=Γ) ((packet R).length+p) a' b (by omega)
  obtain ⟨w,u,o⟩ := d (Γ:=Γ) p k' (r.pad (out_bound (by omega))) (by omega)
  refine ⟨w,(Exec.fst.pair ((Exec.fst.first.pair t.toRight).seq u)).pad ?_,
    o.pad (out_bound (by omega))⟩
  rw [ceiling,allot,← mul_assoc]
  change _ ≤ D*(B+1)
  have c := Nat.mul_le_mul_left D (show weight (make g.read ((packet R).length+p)) +
    weight (make g.core p) ≤ B by omega)
  rw [mul_add] at c
  rw [mul_add D B,mul_one]
  omega

def ticks (g : GeneratorPair) (C L p : ℕ) := C*ceiling (capacity g L p)

theorem program_exec (g : GeneratorPair) :
    ∃ C : ℕ, ∀ {p : ℕ}, 1 ≤ p → ∀ R : Input,
      Returns (program g) (request p R) (Algorithm.compiler g (request p R))
        (ticks g C (packet R).length p) := by
  obtain ⟨A,d⟩ := process_exec g
  refine ⟨A+2200000,?_⟩
  intro p hp R
  let B := capacity g (packet R).length p
  have h : (packet R).length+p+386 ≤ B := Nat.le_add_right _ _
  obtain ⟨a,x,u⟩ := readInput_exec (Γ:=[]) hp R h
  obtain ⟨b,y,v⟩ := d (Γ:=[]) R (le_refl B) u
  rw [ram_reply g hp R]
  refine (x.seq (y.seq (v.reply (p:=p) (by omega)))).pad ?_
  change _ ≤ (A+2200000)*ceiling B
  rw [add_mul]
  have := ceiling_pos B
  omega

theorem capacity_paid {c : UniformCompiler.TwoPass} {g : GeneratorPair} (v : Makes c g) :
    Serial.Paid (capacity g) :=
  (Serial.Paid.sum.add (Serial.Paid.const 386)).add ((Serial.fee_paid v).add (Serial.setup_paid v))

theorem ticks_paid {c : UniformCompiler.TwoPass} {g : GeneratorPair} (v : Makes c g) (C : ℕ) :
    Serial.Paid (ticks g C) :=
  ((capacity_paid v).address ((capacity_paid v).add (Serial.Paid.const 1))).scale C

end SU8.RAM
