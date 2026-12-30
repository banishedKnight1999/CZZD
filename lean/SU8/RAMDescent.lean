import SU8.RAMBatch

/-! The recursive body sees the predecessor in binary. It can invoke that level with
a new input. An unused predecessor incurs no recursive execution. -/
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
def resumeArgs := pair (pair hasMore (seq right left))
  (pair (seq (seq left right) right) (seq right right))

def previous := seq resumeArgs call

theorem resumeArgs_exec (n x y : ℕ) (ctx a : Data) :
    Exec Γ resumeArgs
      (.node (.node (number n) (.node (number x) ctx)) (.node (number y) a))
      (frame n y ctx a) 17 :=
  (Exec.fst.first.pair Exec.snd.first).pair (Exec.fst.second.second.pair Exec.snd.second)

def enterStep := pair (pair (seq hasMore decrement) (seq batchItem left)) (seq right right)

theorem enterStep_exec (n x : ℕ) (ctx a : Data) :
    Exec Γ enterStep (frame (n+1) x ctx a)
      (.node (.node (number n) (.node (number x) ctx)) a) (144*width n+630) :=
  ((((frame_test _ _ _ _).seq (dec_succ n)).pair
    (batchItem_exec _ _ _ _).first).pair Exec.snd.second).pad (by omega)

def levels (p q : Cmd) := branch hasMore (seq enterStep q) (seq batchItem p)

theorem previous_code (n x : ℕ) (h : 18 ≤ m)
    (t : ∀ y {b f}, Stored B B b f → weight (prev y) ≤ B →
      Delivers Γ B (recur p) (frame n y ctx b) (prev y) f (D*weight (prev y))) :
    Repeatable (p::Γ) B D m previous (.node (number n) (.node (number x) ctx)) prev := by
  intro y b f w e
  exact ((t y w e).call.seq (resumeArgs_exec n x y ctx b)).pad (by omega)

theorem levels_exec {base : ℕ → Built} {step : ℕ → ℕ → (ℕ → Built) → Built}
    (h : 640 ≤ D) (hm : 18 ≤ m)
    (zero : ∀ x {b f}, Stored B B b f → weight (base x) ≤ B →
      Delivers (levels p q::Γ) B p (.node (.node (number x) ctx) b)
        (base x) f (D*weight (base x)))
    (succ : ∀ n x r' {b f}, Repeatable (levels p q::Γ) B D m previous
        (.node (number n) (.node (number x) ctx)) r' →
      Stored B B b f → weight (step n x r') ≤ B →
      Delivers (levels p q::Γ) B q (.node (.node (number n) (.node (number x) ctx)) b)
        (step n x r') f (D*weight (step n x r')))
    (n x : ℕ) {a f} (u : Stored B B a f) (b : weight (Generator.descend base step n x) ≤ B) :
    Delivers Γ B (recur (levels p q)) (frame n x ctx a) (Generator.descend base step n x) f
      (D*weight (Generator.descend base step n x)) := by
  induction n generalizing a f x with
  | zero =>
    rw [Generator.descend,weight_extra] at b ⊢
    have e := frame_test (Γ:=levels p q::Γ) 0 x ctx a
    rw [number_zero] at e
    obtain ⟨c,o,l⟩ := (zero x u (by omega)).seq (batchItem_exec _ _ _ _)
    refine ⟨c,(e.no o).recur.pad ?_,l⟩
    rw [mul_add,mul_one];omega
  | succ n ih =>
    rw [Generator.descend,weight_extra] at b ⊢
    have e := frame_test (Γ:=levels p q::Γ) (n+1) x ctx a
    obtain ⟨c,d,i⟩ := number_pos (Nat.succ_ne_zero n)
    rw [i] at e
    have v := succ n x (Generator.descend base step n) (previous_code n x hm ih) u (by omega)
    obtain ⟨l,o,s⟩ := v.seq (enterStep_exec _ _ _ _)
    refine ⟨l,(e.yes o).recur.pad ?_,s⟩
    have := Nat.mul_le_mul_right (width n) h
    rw [mul_add,mul_add];omega

def descendCode (key : K → Cmd) (n x : Ix K) (p q : Cmd) :=
  seq (pair (pair (argCode key n) (argCode key x)) src) (recur (levels p q))

theorem Translates.loop {u : Pattern (Option K)} {v : Pattern (Option (Option K))} (n x : Ix K)
    (l : Translates (m+2) (extend key) nil u p)
    (t : Translates (m+20) (extend (extend key)) previous v q) :
    Translates m key r (.loop n x u v) (descendCode key n x p q) := by
  obtain ⟨L,leftH⟩ := l
  obtain ⟨R,rightH⟩ := t
  refine ⟨L+R+m+640,?_⟩
  intro Γ B D env prev ctx a f h e _ u' s
  rw [Pattern.run,weight_extra] at s ⊢
  have k := major h
  have d := ((e.argument (a:=a) (Γ:=Γ) n).pair (e.argument x)).pair Exec.src
  let base := fun j => u.run (push env j) vacant
  let step := fun j k q' => v.run (push (push env k) j) q'
  have h' := levels_exec (base:=base) (step:=step) (ctx:=ctx) (p:=p) (q:=q)
    (Γ:=Γ) (D:=D) (by omega) (by omega : 18 ≤ m+20)
    (fun i _ _ h₁ h₂ => leftH (minor h (by omega)) (e.extend i) (vacant_code (by omega)) h₁ h₂)
    (fun j i _ _ _ w h₁ h₂ => rightH (minor h (by omega))
      (((e.extend i).extend j).relax (by omega)) w h₁ h₂) (n.eval env) (x.eval env) u'
      (by unfold base step;omega)
  obtain ⟨b,o,s'⟩ := h'.seq d
  refine ⟨b,o.pad ?_,s'⟩
  have := Nat.mul_le_mul_right (n.cost env) (by omega : m+64 ≤ D)
  have := Nat.mul_le_mul_right (x.cost env) (by omega : m+64 ≤ D)
  unfold base step
  simp only [mul_add D,mul_one];omega

end SU8.RAM
