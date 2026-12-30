import SU8.GenerateBranch

/-! The loop binder supplies its index and keeps all previously bound indices available. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
def Ix.rename {J : Type} (p : K → J) : Ix K → Ix J
  | .lit x => .lit x
  | .reg j => .reg (p j)
  | .bin o a b => .bin o (a.rename p) (b.rename p)

theorem Ix.rename_spec {J : Type} {p : K → J} {v : K → ℕ} {w : J → ℕ}
    (h : ∀ k, w (p k) = v k) (t : Ix K) :
    (t.rename p).eval w = t.eval v ∧ (t.rename p).cost w = t.cost v := by
  induction t with
  | lit => exact ⟨rfl,rfl⟩
  | reg => simp [rename,eval,cost,h]
  | bin _ _ _ l r => simp only [rename,eval,cost,l.1,l.2,r.1,r.2,and_self]

theorem Num.move {t : World} (u : Num s a) (f : t.Input → s.Input) (p : s.Key → t.Key)
    (v : ∀ i, s.size (f i) = t.size i) (g : ∀ i k, t.env i (p k) = s.env (f i) k) :
    Num t (fun i => a (f i)) := by
  obtain ⟨x,h,e⟩ := u.code
  exact ⟨x.rename p,fun i => (x.rename_spec (g i)).1.trans (h _),
    (e.restrict f v).weaken fun i => (x.rename_spec (g i)).2.le⟩

def World.each (s : World) (a : Amount s) : World where
  Input := Σ i, Fin (a i)
  Key := Option s.Key
  size i := s.size i.1
  env i := push (s.env i.1) i.2.val
  accept i := s.accept i.1
  prior i := s.prior i.1

theorem Cheap.each (v : Cheap s a) (b : Amount s) :
    Cheap (s.each b) (fun i => a i.1) := v.restrict _ (fun _ => rfl)

theorem Num.each (v : Num s a) (b : Amount s) :
    Num (s.each b) (fun i => a i.1) := v.move _ some (fun _ => rfl) (fun _ _ => rfl)

theorem Num.idx (v : Num s a) : Num (s.each a) (fun i => i.2.val) := by
  apply Num.read (s:=s.each a) none
  exact (v.bits.each a).weaken (fun i => width_mono i.2.isLt.le)

theorem Gen.each (p : Gen s f) (b : Amount s) :
    Gen (s.each b) (fun i => f i.1) := by
  obtain ⟨x,A,h,v⟩ := p
  refine ⟨.outer x,_,h.add (Light.lit 1),fun i u r e => ?_⟩
  rw [Pattern.run]
  exact (v i.1 u r e).extra (by rw [add_assoc];exact le_rfl)

end SU8.Generator
