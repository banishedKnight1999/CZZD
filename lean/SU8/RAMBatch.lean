import SU8.RAMComposition

/-! A batch increments its address and decrements its remaining length in binary.
Only a call to the child sees its extra loop variable. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

variable {K : Type} {key : K → Cmd} {env : K → ℕ} {u v : Pattern K}
variable {D H : ℕ} {prev : ℕ → Built} {z : Built} {ctx : Data}
def suspend (r : Cmd) := up (seq (pair (seq left right) right) r)

theorem Repeatable.suspend (e : Repeatable Γ B D m r ctx prev) (i : ℕ) :
    Repeatable (p::Γ) B D (m+8) (RAM.suspend r) (.node (number i) ctx) prev := by
  intro x a f h b
  obtain ⟨c,t,u⟩ := e x h b
  exact ⟨c,((Exec.fst.second.pair Exec.snd).seq t).up.pad (by omega),u⟩

def frame (n j : ℕ) (ctx a : Data) := Data.node (numbers n j) (.node ctx a)
def hasMore := seq left left

theorem frame_test (n j : ℕ) (ctx a : Data) :
    Exec Γ hasMore (frame n j ctx a) (number n) 3 := Exec.fst.first

def batchItem := pair (pair (seq left right) (seq right left)) (seq right right)

theorem batchItem_exec (n j : ℕ) (ctx a : Data) :
    Exec Γ batchItem (frame n j ctx a) (.node (.node (number j) ctx) a) 11 :=
  (Exec.fst.second.pair Exec.snd.first).pair Exec.snd.second

def nextItem := pair (pair (seq hasMore decrement) (seq (seq left right) increment)) right

theorem dec_succ (n : ℕ) :
    Exec Γ decrement (number (n+1)) (number n) (144*width n+600) := by
  have := width_sum n 1
  rw [show width 1 = 1 by simp [width]] at this
  exact (dec_exec (n+1)).pad (by omega)

theorem nextItem_exec (n j : ℕ) (ctx a : Data) :
    Exec Γ nextItem (frame (n+1) j ctx a) (frame n (j+1) ctx a)
      (144*width n+144*width j+800) :=
  ((((frame_test _ _ _ _).seq (dec_succ n)).pair
    (Exec.fst.second.seq (inc_exec j))).pair Exec.snd).pad (by omega)

def batchBody (p : Cmd) := branch hasMore
  (concatenate (literal [true]) (seq batchItem p) (seq nextItem call)) nil

theorem Delivers.call (h : Delivers Γ B (.recur p) a z f n) :
    Delivers (p::Γ) B .call a z f n := by
  obtain ⟨b,e,t⟩ := h
  exact ⟨b,e.call,t⟩

theorem batch_exec {t : ℕ → Built} (h : 11000*width B ≤ D)
    (items : ∀ j, weight (t j) ≤ B → Delivers (batchBody p::Γ) B p
      (.node (.node (number j) ctx) a) (t j) f (D*weight (t j)))
    (n j : ℕ) (b : weight (batch t n j) ≤ B) :
    Delivers Γ B (recur (batchBody p)) (frame n j ctx a) (batch t n j) f
      (D*weight (batch t n j)) := by
  have d := major h
  induction n generalizing j with
  | zero =>
    have e := frame_test (Γ:=batchBody p::Γ) 0 j ctx a
    rw [number_zero] at e
    refine ⟨_,(e.no Exec.nil).recur.pad ?_,Stored.empty⟩
    simp only [batch,weight,Sheet.fee,zero_add,mul_one]
    omega
  | succ n ih =>
    rw [batch] at b ⊢
    have b' := b
    rw [weight_cat] at b'
    have u := items j (by omega)
    have v := ih (j+1) (by omega)
    have t' := frame_test (Γ:=batchBody p::Γ) (n+1) j ctx a
    obtain ⟨l,r,e⟩ := number_pos (Nat.succ_ne_zero n)
    rw [e] at t'
    have one : Exec (batchBody p::Γ) (literal [true]) (frame (n+1) j ctx a) (number 1) 5 := by
      rw [number_one];exact literal_exec _
    obtain ⟨c,o,s⟩ := (u.seq (batchItem_exec _ _ _ _)).cat
      (v.call.seq (nextItem_exec _ _ _ _)) one b
    refine ⟨_,(t'.yes o).recur.pad ?_,s⟩
    have := Nat.mul_le_mul_right (width n) d
    have := Nat.mul_le_mul_right (width j) d
    rw [weight_cat,max_self]
    simp only [mul_add,mul_one]
    omega

def manyCode (key : K → Cmd) (n : Ix K) (p : Cmd) :=
  seq (pair (pair (argCode key n) nil) src) (recur (batchBody p))

theorem Translates.many {u : Pattern (Option K)} (n : Ix K)
    (l : Translates (m+8) (extend key) (suspend r) u p) :
    Translates m key r (.many n u) (manyCode key n p) := by
  obtain ⟨L,body⟩ := l
  refine ⟨L+m+11000,?_⟩
  intro Γ B D env prev ctx a f h e hv u' s
  rw [Pattern.run,weight_extra] at s ⊢
  let t := fun j => u.run (push env j) prev
  have v (j : ℕ) (hj : weight (t j) ≤ B) : Delivers (batchBody p::Γ) B p
      (.node (.node (number j) ctx) a) (t j) f (D*weight (t j)) :=
    body (minor h (by omega)) ((e.extend j).relax (by omega)) (hv.suspend j) u' hj
  have i := batch_exec (minor h (by omega)) v (n.eval env) 0 (by unfold t;omega)
  have d := ((e.argument (a:=a) (Γ:=Γ) n).pair Exec.nil).pair Exec.src
  rw [← number_zero] at d
  obtain ⟨b,o,s'⟩ := i.seq d
  refine ⟨b,o.pad ?_,s'⟩
  have k := major h
  have := Nat.mul_le_mul_right (n.cost env) (by omega : m+64 ≤ D)
  unfold t
  rw [mul_add D,mul_add D,mul_one];omega

end SU8.RAM
