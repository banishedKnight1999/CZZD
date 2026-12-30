import SU8.ArchiveOutput
import SU8.InputRows

/-! Finalizing the tape verifies all addresses, adds the exact writing cost and
returns two bit strings. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Encoding SU8.WireFormat
namespace SU8.UniformCompiler
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

variable {L p k n : ℕ} {P : Type} {u : P → Bool} {t : Buffer P}
theorem safe_fields {a : Fin n → Line P} (p : ℕ)
    (h : ∀ i j, (a i j).ok k) : ∀ q ∈ fieldPins p a, q.ok k := by
  induction n with
  | zero => simp [fieldPins]
  | succ n ih =>
    intro q hq
    rw [fieldPins] at hq
    rcases List.mem_append.mp hq with s|s
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp s)
      exact h _ _
    · exact ih (a:=fun i => a i.succ) (fun i => h i.succ) q s

theorem field_count (p : ℕ) (a : Fin n → Line P) :
    (fieldPins p a).length = n*(p+9) := by
  induction n with
  | zero => simp [fieldPins]
  | succ n ih =>
    rw [fieldPins,List.length_append,ih,codePins,List.length_reverse,List.length_ofFn,
      Nat.succ_mul,add_comm]

def finish (p : ℕ) (t : Buffer P) (s : Archive P) : Machine P :=
  ⟨t.cells,message p s,proofBits s⟩

variable {s : Archive P} {w : Bus}

theorem finish_valid (p : ℕ) (e : safe t.cells) (h : Stores u t s w) :
    (finish p t s).valid := by
  have r (i j : ℕ) : (peek s i j).ok t.len := (h i j).1
  refine ⟨e,?_,?_⟩
  · intro a ha
    rw [finish,message] at ha
    change a.ok t.cells.length
    rw [t.size]
    rcases List.mem_append.mp ha with m|m
    · exact (shows_lits (u:=u) t (leader p)).1 a m
    rcases List.mem_cons.mp m with rfl|v
    · exact r _ _
    · exact safe_fields (a:=fun i : Fin 63 => peek s (i.val+2)) p (fun i => r _) _ v
  intro a ha
  change a.ok t.cells.length
  rw [t.size]
  exact (shows_binary (h 1) 44).1 a ha

theorem finish_ticks (p : ℕ) (t : Buffer P) (s : Archive P) :
    (finish p t s).ticks = t.len + WireFormat.size p + 44 := by
  simp only [Machine.ticks,finish,t.size,message,List.length_append,List.length_cons,
    List.length_map,leader_length,field_count,proofBits,codePins,List.length_reverse,
    List.length_ofFn,WireFormat.size]
  omega

theorem finish_exec (h : Stores u t s w) (a : Code p) (v : ℕ)
    (hs : w 0 = a.1.toNat) (hr : w 1 = v)
    (hf : ∀ i : Fin 63, w (i.val+2) = twos (fields a.2 i)) :
    (finish p t s).exec u = (WireFormat.write a,binary 44 v) := by
  have g : Bits u t (peek s 0) a.1.toNat := hs ▸ h 0
  have r : Bits u t (peek s 1) v := hr ▸ h 1
  have f (i : Fin 63) : Bits u t (peek s (i.val+2)) (twos (fields a.2 i)) :=
    hf i ▸ h (i.val+2)
  exact Prod.ext (shows_message (w:=a) g f).2 (shows_binary r 44).2

def build (L p : ℕ) (a : Sheet) : Machine (Address L) :=
  let v := Wiring.emit (inputs L p) a
  finish p v.1 v.2

theorem build_bounds (L p : ℕ) (a : Sheet) :
    (build L p a).valid ∧ (build L p a).ticks ≤ a.fee + WireFormat.size p + 44 := by
  obtain ⟨b,g,h⟩ := emit_eval (inputs_eval L p 0) a
  refine ⟨finish_valid p g h,?_⟩
  rw [build,finish_ticks]
  omega

end SU8.UniformCompiler
