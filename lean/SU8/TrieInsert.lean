import SU8.PointerTrie

/-! Updating one cell takes a bounded number of instructions for each address bit.
The machine reconstructs the search path and shares every unaffected subtree. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

open Cmd SU8.IndexBits
variable {s t w v : Word} {i o : Bool}

def writeArgs (a b : Data) (s : Word) := Data.node (.node (string s) a) b

def routeChild := pair (pair (seq (seq left left) right) (seq left descend)) right

theorem routeChild_exec (a b : Data) (i : Bool) (s : Word) :
    Exec Γ routeChild (writeArgs a b (i::s)) (writeArgs (child i a) b s) 19 :=
  (Exec.fst.first.second.pair (descend_exec a i s).toLeft).pair Exec.snd

def parent := seq right (seq left right)

theorem parent_exec (a b c : Data) (s : Word) :
    Exec Γ parent (.node c (writeArgs a b s)) a 5 :=
  Exec.snd.seq Exec.fst.second

def rebuild (i : Bool) :=
  pair (seq parent left)
    (if i then pair (seq parent (go false)) left else pair left (seq parent (go true)))

theorem rebuild_exec (a b c : Data) (s : Word) (i : Bool) :
    Exec Γ (rebuild i) (.node c (writeArgs a b s)) (fork i a c) 19 := by
  have e := parent_exec (Γ:=Γ) a b c s
  cases i
  · exact (e.seq Exec.left).pair (Exec.fst.pair (e.seq (go_exec _ true)))
  · exact (e.seq Exec.left).pair ((e.seq (go_exec _ false)).pair Exec.fst)

def restoreNode := pick (seq right (seq left (seq left left))) rebuild

theorem restoreNode_exec (a b c : Data) (s : Word) (i : Bool) :
    Exec Γ restoreNode (.node c (writeArgs a b (i::s))) (fork i a c) 27 := by
  unfold restoreNode
  exact (Exec.snd.seq (Exec.fst.seq Exec.fst.first)).pick (i:=i) (f:=rebuild) (rebuild_exec a b c (i::s) i)

def insertNode : Cmd :=
  recur (branch (seq left left) (share (seq routeChild call) restoreNode)
    (pair right (seq (seq left right) right)))

theorem insertNode_exec (a b : Data) (s : Word) :
    Exec Γ insertNode (writeArgs a b s) (put b s a) (64*s.length+16) := by
  induction s generalizing a with
  | nil =>
    exact (Exec.fst.first.no (Exec.snd.pair (Exec.fst.second.seq Exec.right))).recur.pad (by decide)
  | cons i s ih =>
    rw [List.length_cons,put]
    exact (Exec.fst.first.yes (((routeChild_exec a b i s).seq
      (ih _).call).share (restoreNode_exec a b _ s i))).recur.pad (by omega)

theorem write_exec (a b : Data) (j : ℕ) :
    Exec Γ insertNode (.node (.node (number j) a) b) (write a j b) (64*Generator.width j+16) :=
  (insertNode_exec _ _ _).pad (by have := code_short j;omega)

end SU8.RAM
