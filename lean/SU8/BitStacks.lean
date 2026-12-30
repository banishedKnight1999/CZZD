import SU8.UniqueDigits

/-! The external tapes and each work tape hold individual bits. A cell at a binary
address and a unary offset has two bit tracks, for presence and value. Random access
pays for both address strings. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

abbrev Memory := Word → ℕ → Bool → Option Bool

def blank : Memory := fun _ _ _ => none

def put (u : Memory) (atKey : Word) (k : ℕ) (side bit : Bool) : Memory :=
  fun w j s => if atKey = w ∧ k = j ∧ side = s then some bit else u w j s

structure Ports where
  input : Word
  first : Word
  second : Word

def Ports.emit (v : Ports) (side bit : Bool) : Ports :=
  if side then {v with second := bit::v.second} else {v with first := bit::v.first}

structure State where
  total : Word
  ptr : Word
  aux : Word
  saved : Word
  offset : ℕ
  memory : Memory
  ports : Ports

inductive Tape
  | total | ptr | aux | saved | input

def State.get (a : State) : Tape → Word
  | .total => a.total
  | .ptr => a.ptr
  | .aux => a.aux
  | .saved => a.saved
  | .input => a.ports.input

def State.set (a : State) (w : Word) : Tape → State
  | .total => {a with total := w}
  | .ptr => {a with ptr := w}
  | .aux => {a with aux := w}
  | .saved => {a with saved := w}
  | .input => {a with ports.input := w}

inductive Op
  | idle
  | pop (r : Tape)
  | push (r : Tape) (b : Bool)
  | next
  | back
  | store (side bit : Bool)
  | emit (side bit : Bool)

def Op.act (a : State) : Op → State
  | .idle => a
  | .pop r => a.set (a.get r).tail r
  | .push r b => a.set (b::a.get r) r
  | .next => {a with offset := a.offset+1}
  | .back => {a with offset := a.offset-1}
  | .store s b => {a with memory := put a.memory a.total a.offset s b}
  | .emit s b => {a with ports := a.ports.emit s b}

def Op.fee (a : State) : Op → ℕ
  | .store _ _ => 2*(a.total.length+a.offset+3)
  | _ => 1

inductive Test
  | more (r : Tape)
  | bit (r : Tape)
  | marked (side : Bool)
  | value (side : Bool)

def Test.read (a : State) : Test → Bool
  | .more r => !(a.get r).isEmpty
  | .bit r => (a.get r).headD false
  | .marked s => (a.memory a.ptr a.offset s).isSome
  | .value s => (a.memory a.ptr a.offset s).getD false

def Test.fee (a : State) : Test → ℕ
  | .marked _ | .value _ => a.ptr.length+a.offset+3
  | _ => 1

inductive Code
  | op (z : Op)
  | seq (p q : Code)
  | test (t : Test) (p q : Code)
  | recur (p : Code)
  | call
  | up (p : Code)

scoped infixr:70 " ▷ₛ " => Code.seq

attribute [local simp] State.get State.set Op.act Op.fee Test.read Test.fee

end SU8.BitRAM
