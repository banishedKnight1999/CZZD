import SU8.BitLowering

/-! Every tree instruction is replaced by elementary bit operations. The same bit
program works for every heap size and every run of its source. -/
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

theorem ptr_test {i : Bool} (e : i = decide (n ≠ 0)) :
    Test.read (state heap u n s f) (.more .ptr) = i := by
  rw [e,Test.read,state,State.get]
  by_cases h : n = 0
  · simp [h,RAM.code_zero]
  simp [RAM.code_nonempty h,h]

theorem Simulates.branch {i : Bool} (l : Simulates G P A X m)
    (cond : ∀ {h y}, Holds h y X → i = decide (y ≠ 0))
    (r : Simulates G (if i then Q else R) A C n) :
    Simulates G (.branch P Q R) A C (m+n+1) := by
  intro B h u x d g a
  obtain ⟨w,t,y,j,f,l,k,s⟩ := l d g (by omega : h.size+m ≤ B)
  obtain ⟨z,o,b,c,q,e,v,r⟩ := r (d.keep j) f (by omega : w.size+n ≤ B)
  refine ⟨_,_,_,j.trans c,q,e,by omega,fun S F => ?_⟩
  have u' := (reload_exec (s:=S) (u:=t) (x:=[]) (k:=0) (t:=code w.size) (f:=F)
    (code y) (code x)).seq (r S F)
  have g' := ptr_test (heap:=w) (u:=t) (s:=stash (code x) S) (f:=F) (cond l)
  have e' := Exec.choose (p:=reload ▷ₛ lower Q) (q:=reload ▷ₛ lower R) g'
    (by rw [apply_ite lower,apply_ite (Code.seq reload)] at u';exact u' :
      Exec (G.map lower) _ _ _ (4*(code y).length+12*(code x).length+7+256*credit B*n+1))
  refine ((save_exec _).seq ((s _ F).seq e')).pad ?_
  have := ptr_short d (by omega : h.size ≤ B)
  have := ptr_short l (by omega : w.size ≤ B)
  have := width_credit B
  simp only [Test.fee,mul_add,mul_one];omega

theorem simulate (c : RAM.Run G P A C m) : Simulates G P A C m := by
  induction c with
  | src =>
    intro B h u x d g a
    refine ⟨_,_,_,.refl _,g,d,by omega,fun _ _ => (Exec.op .idle).pad ?_⟩
    have := width_credit B;simp only [Op.fee,mul_one];omega
  | nil =>
    intro B h u x d g a
    refine ⟨_,_,_,.refl _,g,.nil,by omega,fun S F => ?_⟩
    rw [state,state,RAM.code_zero]
    exact (clear_exec _).pad (by have := ptr_short d (by omega : h.size ≤ B)
                                 have := width_credit B;rw [mul_one];omega)
  | left =>
    intro B h u x d g a
    refine ⟨_,_,_,.refl _,g,d.fetch_left,by omega,fun S F => ?_⟩
    exact (read_left g d (by omega : h.size ≤ B)).pad (by omega)
  | right =>
    intro B h u x d g a
    refine ⟨_,_,_,.refl _,g,d.fetch_right,by omega,fun S F => ?_⟩
    exact (read_right g d (by omega : h.size ≤ B)).pad (by omega)
  | seq _ _ l r => exact l.seq r
  | pair _ _ l r => exact l.pair r
  | yes _ _ l r => exact l.branch (i:=true) (fun d => (decide_eq_true d.nonzero).symm) r
  | no _ _ l r => exact l.branch (i:=false) (fun d => by rw [d.is_nil];rfl) r
  | @recur p G a b m _ l =>
    intro B h u x d g e
    obtain ⟨z,o,y,c,q,t,v,i⟩ := l d g (by omega : h.size+m ≤ B)
    refine ⟨_,_,_,c,q,t,by omega,fun s f => (i s f).recur.pad ?_⟩
    rw [Nat.mul_succ];have := width_credit B;omega
  | @call p G a b m _ l =>
    intro B h u x d g e
    obtain ⟨z,o,y,c,q,t,v,i⟩ := l d g (by omega : h.size+m ≤ B)
    refine ⟨_,_,_,c,q,t,by omega,fun s f => (i s f).recur.call.pad ?_⟩
    rw [Nat.mul_succ];have := width_credit B;omega
  | @up G p a b m q _ l =>
    intro B h u x d g e
    obtain ⟨z,o,y,c,q,t,v,i⟩ := l d g (by omega : h.size+m ≤ B)
    refine ⟨_,_,_,c,q,t,by omega,fun s f => (i s f).up.pad ?_⟩
    rw [Nat.mul_succ];have := width_credit B;omega

end SU8.BitRAM
