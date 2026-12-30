import SU8.BitLoad

/-! The output routine follows each pointer once per occurrence, tests the digit,
and pushes one bit onto the appropriate output stack. -/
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

open RAM (string digit)

def emitWord (side : Bool) : Word → Ports → Ports
  | [],f => f
  | i::w,f => (emitWord side w f).emit side i

theorem emit_first (w : Word) (f : Ports) :
    emitWord false w f = { f with first := w ++ f.first } := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [emitWord,ih];rfl

theorem emit_second (w : Word) (f : Ports) :
    emitWord true w f = { f with second := w ++ f.second } := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [emitWord,ih];rfl

def emitStep (side i : Bool) := reload ▷ₛ fetch true ▷ₛ call ▷ₛ op (.emit side i)

def emitBody (side : Bool) := test (.more .ptr)
  (save ▷ₛ fetch false ▷ₛ choose (.more .ptr) (emitStep side)) (op .idle)

def emit (side : Bool) := recur (emitBody side)

theorem string_bound (d : Holds heap l (string w)) : w.length ≤ l := by
  induction w generalizing l with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    rw [string] at d
    cases d with
    | node _ _ r _ b => exact Nat.succ_le_succ ((ih r).trans b)

theorem emit_exec (side : Bool) (d : Holds heap l (string w)) (g : Models heap u)
    (h : heap.size ≤ B) :
    Exec Γ (emit side) (state heap u l s f) (state heap u 0 s (emitWord side w f))
      (160*credit B*w.length+3) := by
  induction w generalizing l with
  | nil =>
    rw [string] at d
    rw [d.is_nil]
    have e := ptr_test (heap:=heap) (u:=u) (s:=s) (f:=f) (n:=0) (i:=false) rfl
    exact (Exec.no e (Exec.op .idle)).recur.pad (by simp [Op.fee,Test.fee])
  | cons i w ih =>
    rw [string] at d
    have l' : Holds heap (RAM.fetch heap l).1 (digit i) := d.fetch_left
    have r' : Holds heap (RAM.fetch heap l).2 (string w) := d.fetch_right
    have a := read_left (Γ:=emitBody side::Γ) (s:=stash (code l) s) (f:=f) g d h
    have b := read_right (Γ:=emitBody side::Γ) (s:=s) (f:=f) g d h
    have restoreStep := reload_exec (Γ:=emitBody side::Γ) (u:=u) (s:=s)
      (x:=[]) (k:=0) (t:=code heap.size) (f:=f) (code (RAM.fetch heap l).1) (code l)
    have e := ptr_test (heap:=heap) (u:=u) (s:=stash (code l) s) (f:=f) l'.digit_val.symm
    have t := restoreStep.seq (b.seq ((ih r').call.seq (Exec.op (.emit side i))))
    have r := Exec.pick (f:=emitStep side) e t
    have test := ptr_test (heap:=heap) (u:=u) (s:=s) (f:=f) (decide_eq_true d.nonzero).symm
    refine (Exec.yes test ((save_exec _).seq (a.seq r))).recur.pad ?_
    have := ptr_short d h
    have := ptr_short l' h
    have := width_credit B
    simp only [Test.fee,Op.fee,List.length_cons,Nat.mul_succ];omega

def report := save ▷ₛ (fetch false ▷ₛ emit false) ▷ₛ reload ▷ₛ fetch true ▷ₛ emit true

def answer (w v : Word) : Ports := ⟨[],w,v⟩

theorem report_exec (d : Holds heap l (.node (string w) (string v)))
    (g : Models heap u) (h : heap.size ≤ B) :
    Exec Γ report (state heap u l [] (io [])) (state heap u 0 [] (answer w v))
      (512*credit B*(B+1)) := by
  have a : Holds heap (RAM.fetch heap l).1 (string w) := d.fetch_left
  have b : Holds heap (RAM.fetch heap l).2 (string v) := d.fetch_right
  have l' := (read_left (Γ:=Γ) (s:=stash (code l) []) (f:=io []) g d h).seq
    (emit_exec false a g h)
  let f' := emitWord false w (io [])
  have r' := (read_right (Γ:=Γ) (s:=[]) (f:=f') g d h).seq (emit_exec true b g h)
  have e : emitWord true v f' = answer w v := by
    unfold f';rw [emit_second,emit_first];simp [io,answer]
  rw [e] at r'
  refine ((save_exec _).seq (l'.seq ((reload_exec _ _).seq r'))).pad ?_
  have := ptr_short d h
  have := width_credit B
  have k := Nat.mul_le_mul_left (credit B) ((string_bound a).trans (a.bound.trans h))
  have j := Nat.mul_le_mul_left (credit B) ((string_bound b).trans (b.bound.trans h))
  rw [RAM.code_zero,List.length_nil]
  simp only [mul_add,mul_one,mul_assoc];omega

end SU8.BitRAM
