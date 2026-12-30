import SU8.WordGadgets

/-! Realize a word circuit as a sequence of fan-in-two Boolean gates with the same fee bound. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}
open SU8.BitNetwork
variable {I : Type} {r : I → Bus} {s t : Bank I}

def Words (s : Bank I) (r : I → Bus) := ∀ j, Word s (fun x => r x j)

theorem Words.mono (a : Words s r) (e : Run s n t) : Words t r :=
  fun j => (a j).mono e

theorem UnitOp.build (u : UnitOp) (a : Words s r) :
    ∃ t, Run s u.fee t ∧ Word t (fun x => u.eval (r x)) := by
  have f (j n : ℕ) : Fits n (fun x => r x j % 2^n) := fun _ => cut_lt _ _
  cases u with
  | copy i d b => exact ⟨s,(Run.skip _).pad (Nat.zero_le _),((a i).div d).mod b⟩
  | lit b v => exact ⟨s,(Run.skip _).pad (Nat.zero_le _),number s (cut b v)⟩
  | up b d => exact ⟨s,(Run.skip _).pad (Nat.zero_le _),((a 0).mod b).up d⟩
  | plus b =>
    obtain ⟨t,h,p⟩ := BitNetwork.add ((a 0).mod b) ((a 1).mod b) (f 0 b) (f 1 b)
    exact ⟨t,h.pad (by rw [fee];omega),p⟩
  | minus b =>
    obtain ⟨t,h,p,_⟩ := subtract ((a 0).mod b) ((a 1).mod b) (f 0 b) (f 1 b)
    exact ⟨t,h.pad (by rw [fee];omega),p⟩
  | cmp b =>
    obtain ⟨t,h,p⟩ := BitNetwork.le ((a 0).mod b) ((a 1).mod b) (f 0 b) (f 1 b)
    exact ⟨t,h.pad (by rw [fee];omega),cast_word p⟩
  | choose b =>
    obtain ⟨t,h,p⟩ := select (a 0 0) ((a 1).mod b) ((a 2).mod b) (f 1 b) (f 2 b)
    exact ⟨t,h.pad (by rw [fee];omega),p⟩
  | lut q =>
    obtain ⟨t,h,p⟩ := gate (a 0 0) (a 1 0) q.apply
    exact ⟨t,h.pad (by rw [fee];decide),cast_word p⟩

theorem Sheet.build (z : Sheet) (a : Words s r) :
    ∃ t, Run s z.fee t ∧ Words t (fun x => z.run (r x)) := by
  induction z generalizing r s with
  | empty => exact ⟨_,Run.skip _,fun _ => number _ 0⟩
  | unit u =>
    obtain ⟨t,h,p⟩ := u.build a
    refine ⟨_,h,?_⟩
    intro j
    cases j with
    | zero => exact p
    | succ j => simp only [run,pack,Nat.succ_ne_zero,if_false];exact number _ 0
  | cat k x y ix iy =>
    obtain ⟨u,h,p⟩ := ix a
    obtain ⟨v,g,q⟩ := iy (a.mono h)
    refine ⟨v,(h.seq g).pad (by rw [fee];omega),?_⟩
    intro j
    by_cases b : j < k
    · simp only [run,merge,if_pos b];exact (p j).mono g
    simp only [run,merge,if_neg b];exact q (j-k)
  | pipe x y ix iy =>
    obtain ⟨u,h,p⟩ := ix a
    obtain ⟨v,g,q⟩ := iy p
    exact ⟨v,(h.seq g).pad (by rw [fee];omega),q⟩

end SU8.Board
