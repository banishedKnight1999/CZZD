import SU8.Netlist

/-! Reification preserves the value of every available wire. The same address works
on every input. -/
open SU8.BitNetwork
namespace SU8.Net
set_option maxHeartbeats 850000
variable {P I : Type}
def InPlace (w : I → P → Bool) (s : Bank I) (t : Tape P) :=
  ∀ f ∈ s, ∃ p : Pin P, p.ok t.length ∧ ∀ i, p.read (w i) (eval (w i) t) = f i

variable {w : I → P → Bool} {s r : Bank I} {t : Tape P}

theorem InPlace.get (h : InPlace w s t) {f : Wire I} (e : Has s f) :
    ∃ p : Pin P, p.ok t.length ∧ ∀ i, p.read (w i) (eval (w i) t) = f i := by
  rcases e with m|⟨b,rfl⟩
  · exact h f m
  exact ⟨.lit b,trivial,fun _ => rfl⟩

theorem Pin.grow {n : ℕ} {p : Pin P} (h : p.ok n) : p.ok (n+1) := by
  cases p with
  | loc j => exact Nat.lt_succ_of_lt h
  | lit | port => trivial

theorem InPlace.more (h : InPlace w s t) (c : Cell P) : InPlace w s (c::t) := by
  intro f e
  obtain ⟨a,b,v⟩ := h f e
  refine ⟨a,Pin.grow b,fun i => ?_⟩
  rw [eval_cons,Cell.step,Pin.stable b _ _ (clock _ _),v]

theorem insert_cell (h : InPlace w s t) {f g : Wire I} (a : Has s f) (b : Has s g)
    (u : Bool → Bool → Bool) (v : safe t) :
    ∃ c, safe (c::t) ∧ InPlace w (insert (fun i => u (f i) (g i)) s) (c::t) := by
  obtain ⟨p,hp,ep⟩ := h.get a
  obtain ⟨q,hq,eq⟩ := h.get b
  refine ⟨⟨p,q,truth u⟩,⟨hp,hq,v⟩,?_⟩
  intro z m
  rcases Set.mem_insert_iff.mp m with rfl|k
  · refine ⟨.loc t.length,by simp [Pin.ok],fun i => ?_⟩
    rw [eval_cons,Cell.step,Pin.read,Array.getElem?_push]
    simp [clock,ep,eq,truth_eval]
  exact h.more _ _ k

theorem reify {m : ℕ} (e : Run s m r) (h : InPlace w s t) (v : safe t) :
    ∃ d, safe d ∧ d.length ≤ t.length + m ∧ InPlace w r d := by
  induction e generalizing t with
  | skip => exact ⟨t,v,by simp,h⟩
  | gate a b u =>
    obtain ⟨c,hc,l⟩ := insert_cell h a b u v
    exact ⟨c::t,hc,le_rfl,l⟩
  | seq _ _ ih jh =>
    obtain ⟨a,g,b,c⟩ := ih h v
    obtain ⟨d,l,n,e⟩ := jh c g
    exact ⟨d,l,by omega,e⟩
  | bound _ _ ih =>
    obtain ⟨a,g,b,c⟩ := ih h v
    exact ⟨a,g,by omega,c⟩

end SU8.Net
