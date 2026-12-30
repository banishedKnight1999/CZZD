import SU8.BitMemory

/-! A binary instruction reads two addresses and a four-bit truth table. The clock
assigns its output address. Replay over a bit array agrees with evaluation in the
abstract net. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
variable {r : List Bool} {u : Address L → Bool}
open SU8.WireFormat

def putPin (w : ℕ) (p : Pin (Address L)) := binary w (address p)

def fetch (w : ℕ) (s : Array Bool) (b : List Bool) :=
  (peek s (unsigned (b.take w)),b.drop w)

theorem fetch_spec (h : Supplies r u) (s : Array Bool) (a : Pin (Address L))
    (v : a.ok n) (e : base L+n ≤ 2^w) (b : List Bool) :
    fetch w (memory r s) (putPin w a ++ b) = (a.read u s,b) := by
  rw [fetch,putPin,(split_binary _ _ _).1,(split_binary _ _ _).2,
    unsigned_binary _ _ ((address_lt v).trans_le e),h.lookup]

def putCell (w : ℕ) (c : Cell (Address L)) : List Bool :=
  putPin w c.x ++ (putPin w c.y ++ [c.op.ff,c.op.ft,c.op.tf,c.op.tt])

def act (s : Array Bool) (x y : Bool) : List Bool → Array Bool × List Bool
  | a::b::c::d::v => (s.push (Table.apply ⟨a,b,c,d⟩ x y),v)
  | _ => (s,[])

def runCell (w : ℕ) (s : Array Bool) (b : List Bool) :=
  let (x,a) := fetch w s b
  let (y,d) := fetch w s a
  act s x y d

theorem runCell_spec (h : Supplies r u) (s : Array Bool) (c : Cell (Address L))
    (a : c.x.ok n) (d : c.y.ok n) (e : base L+n ≤ 2^w) (b : List Bool) :
    runCell w (memory r s) (putCell w c ++ b) = (memory r (c.step u s),b) := by
  rw [putCell,List.append_assoc,List.append_assoc,runCell,fetch_spec h s _ a e]
  simp only [fetch_spec h s _ d e]
  simp only [List.cons_append,List.nil_append,act,memory,Cell.step,
    Array.append_push]

def putTape (w : ℕ) (t : Tape (Address L)) := t.reverse.flatMap (putCell w)

def play (w : ℕ) : ℕ → Array Bool → List Bool → Array Bool × List Bool
  | 0,s,b => (s,b)
  | k+1,s,b =>
    let (s',b') := runCell w s b
    play w k s' b'

theorem play_tail (w k : ℕ) (s : Array Bool) (b : List Bool) :
    play w (k+1) s b = Function.uncurry (runCell w) (play w k s b) := by
  induction k generalizing s b with
  | zero => rfl
  | succ k ih =>
    exact ih (runCell w s b).1 (runCell w s b).2

theorem play_spec (h : Supplies r u) {t : Tape (Address L)} (v : safe t)
    (e : base L+t.length ≤ 2^w) (b : List Bool) :
    play w t.length (memory r #[]) (putTape w t ++ b) = (memory r (Net.eval u t),b) := by
  induction t generalizing b with
  | nil => rfl
  | cons c t ih =>
    rw [List.length_cons] at e
    have f : base L+t.length ≤ 2^w := by omega
    have z : putTape w (c::t) = putTape w t ++ putCell w c := by
      rw [putTape,List.reverse_cons,List.flatMap_append,List.flatMap_singleton];rfl
    rw [List.length_cons,play_tail,z,List.append_assoc,ih v.2.2 f,eval_cons]
    exact runCell_spec h _ _ v.1 v.2.1 f _

end SU8.Serial
