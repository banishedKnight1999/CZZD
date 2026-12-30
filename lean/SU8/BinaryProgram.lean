import SU8.BitInterpreter

/-! A self-delimiting header specifies the address width and three counts. The
executor reads only a list of bits and its initialized input memory. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
variable {r : List Bool} {u : Address L → Bool}
open SU8.WireFormat

def putPins (w : ℕ) (a : List (Pin (Address L))) := a.flatMap (putPin w)

def copyOut (w : ℕ) (s : Array Bool) : ℕ → List Bool → List Bool × List Bool
  | 0,b => ([],b)
  | k+1,b =>
    let (x,a) := fetch w s b
    let (y,d) := copyOut w s k a
    (x::y,d)

theorem copyOut_spec (h : Supplies r u) (s : Array Bool) {a : List (Pin (Address L))}
    (v : ∀ p ∈ a, p.ok n) (e : base L+n ≤ 2^w) (b : List Bool) :
    copyOut w (memory r s) a.length (putPins w a ++ b) = (a.map (Pin.read u s),b) := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    rw [List.length_cons,putPins,List.flatMap_cons,List.append_assoc,copyOut,
      fetch_spec h s _ (v x List.mem_cons_self) e]
    exact congrArg (fun y : List Bool × List Bool => (x.read u s::y.1,y.2))
      (ih (fun p hp => v p (List.mem_cons_of_mem _ hp)))

def addressBits (m : Machine (Address L)) := width (base L + m.ticks)

def putHead (w t x y : ℕ) :=
  List.replicate w false ++ true :: (binary w t ++ (binary w x ++ binary w y))

def pack (m : Machine (Address L)) :=
  let w := addressBits m
  putHead w m.tape.length m.message.length m.report.length ++
    (putTape w m.tape ++ (putPins w m.message ++ putPins w m.report))

def count (w : ℕ) (b : List Bool) := (unsigned (b.take w),b.drop w)

def readHead (b : List Bool) :=
  let w := zeros b
  let (t,a) := count w (b.drop (w+1))
  let (x,c) := count w a
  let (y,d) := count w c
  (w,t,x,y,d)

theorem count_spec {j : ℕ} (h : j < 2^w) (b : List Bool) :
    count w (binary w j ++ b) = (j,b) := by
  rw [count,(split_binary _ _ _).1,(split_binary _ _ _).2,unsigned_binary _ _ h]

theorem readHead_spec {t x y : ℕ} (a : t < 2^w) (c : x < 2^w) (d : y < 2^w)
    (b : List Bool) : readHead (putHead w t x y ++ b) = (w,t,x,y,b) := by
  simp only [readHead,putHead,List.append_assoc,List.cons_append,(strip _ _).1,(strip _ _).2,
    count_spec a,count_spec c,count_spec d]

def execute (r b : List Bool) :=
  let (w,t,x,y,d) := readHead b
  let (s,a) := play w t (memory r #[]) d
  let (v,c) := copyOut w s x a
  let (z,_) := copyOut w s y c
  (v,z)

theorem execute_spec (h : Supplies r u) {m : Machine (Address L)} (v : m.valid) :
    execute r (pack m) = m.exec u := by
  have g : base L + m.ticks < 2^addressBits m := width_lt _
  rw [Machine.ticks] at g
  have a : base L+m.tape.length ≤ 2^addressBits m := by omega
  have e := copyOut_spec h (Net.eval u m.tape) v.2.2 a []
  rw [List.append_nil] at e
  simp only [execute,pack,readHead_spec (w:=addressBits m)
    (t:=m.tape.length) (x:=m.message.length) (y:=m.report.length)
    (by omega) (by omega) (by omega),play_spec h v.1 a,copyOut_spec h _ v.2.1 a,e]
  rfl

end SU8.Serial
