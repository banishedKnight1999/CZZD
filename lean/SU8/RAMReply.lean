import SU8.RAMIngress

/-! Reading the sign bit, 63 fields and 44 certificate bits directly from the bus
produces the same pair of words as the finite binary network. -/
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
open UniformCompiler (fieldPins shows_binary)

def blocks (p : ℕ) (f : Bus) : ℕ → ℕ → Word
  | 0,_ => []
  | n+1,j => binary (p+9) (f j) ++ blocks p f n (j+1)

def replyWords (p : ℕ) (f : Bus) :=
  (leader p ++ (f 0).testBit 0 :: blocks p f 63 2,binary 44 (f 1))

theorem shows_blocks {P : Type} {u : P → Bool} {t : Wiring.Buffer P}
    {s : Wiring.Archive P} (h : Wiring.Stores u t s f) (n j : ℕ) :
    UniformCompiler.Shows u t (fieldPins p (fun i : Fin n => Wiring.peek s (j+i.val)))
      (blocks p f n j) := by
  induction n generalizing j with
  | zero => exact ⟨by simp [fieldPins],rfl⟩
  | succ n ih =>
    rw [fieldPins,blocks]
    have e (i : Fin n) : j+i.succ.val = j+1+i.val := by rw [Fin.val_succ];omega
    simp only [Fin.val_zero,add_zero,e]
    exact (shows_binary (h j) _).append (ih _)

theorem reply_eval (R : Input) (L p : ℕ) (s : Sheet) :
    (UniformCompiler.build L p s).exec (Net.ports R) =
      replyWords p (s.run (registers L p R)) := by
  obtain ⟨_,_,h⟩ := Wiring.emit_eval (UniformCompiler.inputs_eval L p R) s
  have e := shows_blocks (p:=p) h 63 2
  simp only [add_comm 2] at e
  have d := (UniformCompiler.shows_lits _ (leader p)).append
    (UniformCompiler.Shows.cons (h 0 0) e)
  exact Prod.ext d.2 (shows_binary (h 1) 44).2

def finalBus (g : GeneratorPair) (p : ℕ) (R : Input) :=
  (Serial.stages g (packet R).length p).output.run (registers (packet R).length p R)

theorem ram_reply (g : GeneratorPair) (hp : 1 ≤ p) (R : Input) :
    Algorithm.compiler g (Algorithm.request p R) = replyWords p (finalBus g p R) := by
  rw [Algorithm.binary_eq g hp,Serial.compile,Serial.image,
    Serial.execute_spec (Serial.packet_supplies R)
      (by rw [Serial.network_build];exact (UniformCompiler.build_bounds _ _ _).1),
    Serial.network_build]
  exact reply_eval _ _ _ _

end SU8.RAM
