import SU8.RegisterBounds
import SU8.RegisterMap

/-! A stage describes the public input sizes and the initial wires.
An index fixes the available widths, never the data on these wires.
Every bound below uses the same constants across the whole family. -/
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 850000

structure Stage where
  Shape : Type
  In : Shape → Type
  bits : Shape → ℕ
  pos : ∀ i, 1 ≤ bits i
  base : (i : Shape) → Bank (In i)
  Key : Type
  read : (i : Shape) → In i → Key → ℕ

abbrev Val (S : Stage) (α : Type) := ∀ i, S.In i → α
abbrev Banks (S : Stage) := (i : S.Shape) → Bank (S.In i)

def Feeds {I : Type} (s b : Bank I) := ∀ f ∈ b, Has s f

variable {I : Type} {s t u : Bank I} {k : ℕ}

theorem Feeds.refl (s : Bank I) : Feeds s s := fun _ h => Or.inl h

theorem Feeds.trans (h : Feeds s t) (e : Feeds t u) : Feeds s u := by
  intro f hf
  exact (e f hf).elim (h _) Or.inr

theorem Feeds.mono (h : Feeds s u) (e : Run s k t) : Feeds t u :=
  fun _ hf => (h _ hf).mono e

def register (a : I → ℕ) := Set.range (Bit a)

theorem word : ∀ {a : I → ℕ}, Feeds s (register a) ↔ Word s a := by
  intro a
  exact ⟨fun h i => h _ ⟨i,rfl⟩,fun h _ ⟨i,hi⟩ => hi ▸ h i⟩

theorem flag {a : Wire I} : Feeds s {a} ↔ Has s a :=
  ⟨fun h => h _ rfl,fun h _ e => (Set.mem_singleton_iff.mp e).symm ▸ h⟩

theorem join : Feeds s (t ∪ u) ↔ Feeds s t ∧ Feeds s u :=
  ⟨fun h => ⟨fun _ e => h _ (Or.inl e),fun _ e => h _ (Or.inr e)⟩,
    fun h f e => e.elim (h.1 f) (h.2 f)⟩

def Can (S : Stage) (r : Banks S) :=
  ∃ f, Quasi f ∧ ∀ i s, Feeds s (S.base i) →
    ∃ t, Run s (f (S.bits i)) t ∧ Feeds t (r i)

variable {S : Stage} {r q v : Banks S}

theorem Can.free (h : ∀ i, Feeds (S.base i) (r i)) : Can S r :=
  ⟨_,Quasi.constant 0,fun i s e => ⟨s,.skip _,e.trans (h i)⟩⟩

theorem Can.provides (h : Can S r) (b : ∀ i, Feeds (r i) (q i)) : Can S q := by
  obtain ⟨f,c,e⟩ := h
  refine ⟨f,c,fun i s d => ?_⟩
  obtain ⟨t,g,p⟩ := e i s d
  exact ⟨t,g,p.trans (b i)⟩

theorem Can.then_run (h : Can S r) {f : ℕ → ℕ} (c : Quasi f)
    (b : ∀ i s, Feeds s (r i) → ∃ t, Run s (f (S.bits i)) t ∧ Feeds t (q i)) : Can S q := by
  obtain ⟨g,d,e⟩ := h
  refine ⟨_,d.add c,fun i s u => ?_⟩
  obtain ⟨t,j,p⟩ := e i s u
  obtain ⟨v,l,a⟩ := b i t p
  exact ⟨v,j.seq l,a⟩

theorem Can.both (h : Can S r) (g : Can S q) : Can S (fun i => r i ∪ q i) := by
  obtain ⟨f,c,e⟩ := h
  obtain ⟨j,d,u⟩ := g
  refine ⟨_,c.add d,fun i s b => ?_⟩
  obtain ⟨t,l,a⟩ := e i s b
  obtain ⟨v,m,p⟩ := u i t (b.mono l)
  exact ⟨v,l.seq m,join.mpr ⟨a.mono m,p⟩⟩

def data (a : Val S ℕ) : Banks S := fun i => register (a i)
def tag (c : Val S Bool) : Banks S := fun i => {c i}

def FitsLinear (S : Stage) (a : Val S ℕ) :=
  ∃ C, 1 ≤ C ∧ ∀ i, Fits (C*S.bits i) (a i)

/-- A single piece of syntax. Neither the address selection nor the
syntax tree is allowed to depend on the public sizes or data. -/
def Uniform (S : Stage) (a : Val S ℕ) :=
  ∃ (t : Program.Tree S.Key) (C : ℕ), ∀ i x k, C ≤ k →
    t.eval ⟨S.bits i,k⟩ (S.read i x) = a i x

structure B (S : Stage) (c : Val S Bool) : Prop where
  build : Can S (tag (S:=S) c)
  program : Uniform S (fun i x => (c i x).toNat)

structure N (S : Stage) (a : Val S ℕ) : Prop where
  width : FitsLinear S a
  build : Can S (data (S:=S) a)
  program : Uniform S a

structure Z (S : Stage) (z : Val S ℤ) : Prop where
  plus : N S (fun i x => (z i x).toNat)
  minus : N S (fun i x => (-(z i x)).toNat)

end SU8.Circuit
