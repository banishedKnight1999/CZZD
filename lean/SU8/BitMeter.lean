import SU8.BitStacks

/-! The meter charges all instruction dispatches, binary tests, work tape updates
and addresses. The bound judgment retains a derivation at the exact cost. -/
namespace SU8.BitRAM
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open RAM (Word)
open Generator (width width_pos width_mono)
open IndexBits (code)

open Code

inductive Run : List Code → Code → State → State → ℕ → Prop where
  | op (o : Op) : Run Γ (.op o) a (o.act a) (o.fee a)
  | seq : Run Γ p a b m → Run Γ q b c n → Run Γ (.seq p q) a c (m+n+1)
  | yes {t : Test} : t.read a = true → Run Γ p a b m → Run Γ (.test t p q) a b (t.fee a+m)
  | no {t : Test} : t.read a = false → Run Γ q a b m → Run Γ (.test t p q) a b (t.fee a+m)
  | recur : Run (p::Γ) p a b m → Run Γ (.recur p) a b (m+1)
  | call : Run (p::Γ) p a b m → Run (p::Γ) .call a b (m+1)
  | up : Run Γ p a b m → Run (q::Γ) (.up p) a b (m+1)

def Exec (Γ : List Code) (p : Code) (a b : State) (m : ℕ) :=
  ∃ k, Run Γ p a b k ∧ k ≤ m

variable {p q r : Code} {a b c d : State} {Γ : List Code} {m n k j B : ℕ}
variable {i o side : Bool} {w v t x y z s : Word} {u : Memory} {f : Ports}

theorem Run.bound (h : Run Γ p a b n) : Exec Γ p a b n := ⟨n,h,le_rfl⟩

theorem Exec.pad (h : Exec Γ p a b m) (e : m ≤ n) : Exec Γ p a b n := by
  obtain ⟨k,t,u⟩ := h
  exact ⟨k,t,u.trans e⟩

theorem Exec.op (o : Op) : Exec Γ (.op o) a (o.act a) (o.fee a) := (Run.op o).bound

theorem Exec.seq (h : Exec Γ p a b m) (v : Exec Γ q b c n) :
    Exec Γ (p ▷ₛ q) a c (m+n+1) := by
  obtain ⟨_,g,e⟩ := h
  obtain ⟨_,t,u⟩ := v
  exact ⟨_,g.seq t,by omega⟩

theorem Exec.yes {t : Test} (e : t.read a = true) (h : Exec Γ p a b m) :
    Exec Γ (.test t p q) a b (t.fee a+m) := by
  obtain ⟨_,g,v⟩ := h
  exact ⟨_,.yes e g,Nat.add_le_add_left v _⟩

theorem Exec.no {t : Test} (e : t.read a = false) (h : Exec Γ q a b m) :
    Exec Γ (.test t p q) a b (t.fee a+m) := by
  obtain ⟨_,g,v⟩ := h
  exact ⟨_,.no e g,Nat.add_le_add_left v _⟩

theorem Exec.choose {t : Test} (e : t.read a = i) (h : Exec Γ (if i then p else q) a b m) :
    Exec Γ (.test t p q) a b (t.fee a+m) := by
  cases i
  · exact .no e h
  exact .yes e h

theorem Exec.recur (h : Exec (p::Γ) p a b m) :
    Exec Γ (.recur p) a b (m+1) := by
  obtain ⟨_,g,v⟩ := h
  exact ⟨_,.recur g,by omega⟩

theorem Exec.call (h : Exec Γ (.recur p) a b m) : Exec (p::Γ) .call a b m := by
  obtain ⟨_,g,v⟩ := h
  cases g with
  | recur g => exact ⟨_,.call g,v⟩

theorem Exec.up (h : Exec Γ p a b m) : Exec (q::Γ) (.up p) a b (m+1) := by
  obtain ⟨_,g,v⟩ := h
  exact ⟨_,.up g,by omega⟩

def choose (t : Test) (branches : Bool → Code) := test t (branches true) (branches false)

theorem Exec.pick {t : Test} {f : Bool → Code} (e : t.read a = i) (h : Exec Γ (f i) a b m) :
    Exec Γ (BitRAM.choose t f) a b (t.fee a+m) := by
  cases i
  · exact .no e h
  exact .yes e h

end SU8.BitRAM
