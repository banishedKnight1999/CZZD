import SU8.ReifyTape
import SU8.FastOutput

/-! Output addresses are fixed for the whole input domain. The clock also charges
for reading both strings. -/
open SU8.BitNetwork
namespace SU8.Net
set_option maxHeartbeats 850000
variable {P I : Type}
open SU8.Circuit SU8.OutputCost
variable {w : I → P → Bool} {s : Bank I} {t : Tape P}

theorem read_pins (h : InPlace w s t) (l : List (Wire I)) (a : ∀ u ∈ l, Has s u) :
    ∃ p : List (Pin P), (∀ z ∈ p, z.ok t.length) ∧ ∀ i,
      p.map (Pin.read (w i) (eval (w i) t)) = l.map (fun f => f i) := by
  induction l with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons u l ih =>
    obtain ⟨p,b,c⟩ := h.get (a u (by simp))
    obtain ⟨ps,d,e⟩ := ih (fun _ m => a _ (List.mem_cons_of_mem _ m))
    refine ⟨p::ps,?_,fun i => by rw [List.map_cons,List.map_cons,c,e]⟩
    intro z g
    rcases List.mem_cons.mp g with rfl|m
    · exact b
    exact d _ m

theorem signals (h : InPlace w s t) {a : I → List Bool} (b : Present s a) :
    ∃ p : List (Pin P), (∀ z ∈ p, z.ok t.length) ∧
      ∀ i, p.map (Pin.read (w i) (eval (w i) t)) = a i := by
  obtain ⟨l,m,n⟩ := b
  obtain ⟨p,e,r⟩ := read_pins h l m
  exact ⟨p,e,fun i => (r i).trans (n i)⟩

theorem compile_pins (h : InPlace w s []) {m n : ℕ} {a b : I → List Bool}
    (cost : ∃ r, Run s m r ∧ Present r a ∧ Present r b)
    (hlen : ∀ i, (a i).length + (b i).length ≤ n) :
    ∃ e : Machine P, e.valid ∧ e.ticks ≤ m+n ∧ ∀ i, e.exec (w i) = (a i,b i) := by
  by_cases ex : Nonempty I
  · obtain ⟨r,f,g,k⟩ := cost
    obtain ⟨d,v,l,p⟩ := reify f h trivial
    obtain ⟨q,c,sq⟩ := signals p g
    obtain ⟨z,u,sz⟩ := signals p k
    refine ⟨⟨d,q,z⟩,⟨v,c,u⟩,?_,fun i => Prod.ext (sq i) (sz i)⟩
    obtain ⟨x⟩ := ex
    have t := hlen x
    rw [← sq,← sz,List.length_map,List.length_map] at t
    change d.length + q.length + z.length ≤ _
    simp at l
    omega
  exact ⟨⟨[],[],[]⟩,⟨trivial,by simp,by simp⟩,Nat.zero_le _,fun i => (ex ⟨i⟩).elim⟩

end SU8.Net
