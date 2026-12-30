import SU8.PointerWords

/-! Deterministic execution on bit strings. A run returns the same pair of strings
at every larger transition budget. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

def start (p : Cmd) (w : Word) : State :=
  let (u,x) := load w
  ⟨u,x,[.start [] p]⟩

def output (s : State) : Option (Word × Word) :=
  if s.stack.isEmpty then some (recover s.heap s.result) else none

def execute (p : Cmd) (w : Word) (n : ℕ) := output (advance n (start p w))

def Returns (p : Cmd) (w : Word) (v : Word × Word) (m : ℕ) :=
  Exec [] p (string w) (.node (string v.1) (string v.2)) m

variable {w : Word} {v y : Word × Word} {x : ℕ} {s : State}

theorem output_fixed (h : output s = some v) (k : ℕ) : output (advance k s) = some v := by
  obtain ⟨u,t,_|⟨h',s⟩⟩ := s
  · rw [advance_done];exact h
  · simp [output] at h

theorem execute_mono (h : execute p w n = some v) (e : n ≤ k) : execute p w k = some v := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [execute,advance_add]
  exact output_fixed h i

theorem execute_unique (h : execute p w n = some v) (e : execute p w m = some y) :
    v = y := Option.some.inj ((execute_mono h (le_max_left n m)).symm.trans
      (execute_mono e (le_max_right n m)))

theorem Returns.halt (h : Returns p w v m) :
    ∃ t ≤ 3*m, ∃ u x, u.size ≤ w.length+1+m ∧
      advance t (start p w) = ⟨u,x,[]⟩ ∧ recover u x = v := by
  obtain ⟨v',x,_,r,d,a⟩ := Exec.simulate h (load_spec w).2.2
  obtain ⟨t,i,e⟩ := a []
  rw [(load_spec w).1] at d
  exact ⟨t,e,v',x,d,i,recover_spec r⟩

theorem Returns.execute (h : Returns p w v m) (e : 3*m ≤ n) :
    RAM.execute p w n = some v := by
  obtain ⟨t,h₀,u,x,_,i,d⟩ := h.halt
  apply execute_mono _ (h₀.trans e)
  rw [RAM.execute,i,output]
  exact congrArg some d

theorem Returns.unique (h : Returns p w v m) (e : Returns p w y n) : v = y :=
  execute_unique (h.execute le_rfl) (e.execute le_rfl)

end SU8.RAM
