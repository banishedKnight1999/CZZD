import SU8.RegisterBounds

/-! An enclosing program can be used inside any loop by renaming its input addresses. -/
namespace SU8.Program
set_option maxHeartbeats 950000
set_option maxRecDepth 9000

variable {P Q : Type}
def Frame.map (f : P → Q) : Frame P → Frame Q
  | .source p => .source (f p)
  | .index => .index
  | .first => .first
  | .second => .second

def Tree.map {P Q : Type} (h : P → Q) : Tree P → Tree Q
  | .lit x => .lit x
  | .load p => .load (h p)
  | .size => .size
  | .bin o x y => .bin o (x.map h) (y.map h)
  | .mux c x y => .mux (c.map h) (x.map h) (y.map h)
  | .repeat v m a b f g => .repeat v (m.map h) (a.map h) (b.map h)
    (f.map (Frame.map h)) (g.map (Frame.map h))

theorem frame_map {r : P → ℕ} {s : Q → ℕ} {h : P → Q} (u : ∀ a, s (h a) = r a)
    (j : ℕ) (d : ℕ × ℕ) (a : Frame P) :
    frame s j d (Frame.map h a) = frame r j d a := by
  cases a <;> first | rfl | exact u _

theorem Tree.renamed (l : Limits) (t : Tree P) (h : P → Q) (r : P → ℕ) (s : Q → ℕ)
    (u : ∀ a, s (h a) = r a) :
    (t.map h).eval l s = t.eval l r := by
  induction t generalizing Q with
  | lit | size => simp only [map,eval]
  | load => simp only [map,eval,u]
  | bin _ _ _ a b => rw [map,eval,eval,a h r s u,b h r s u]
  | mux _ _ _ a b c => rw [map,eval,eval,a h r s u,b h r s u,c h r s u]
  | «repeat» v m a b f g hm ha hb hf hg =>
    have ef (j : ℕ) (d : ℕ × ℕ) :=
      hf (Frame.map h) (frame r j d) (frame s j d) (frame_map u j d)
    have eg (j : ℕ) (d : ℕ × ℕ) :=
      hg (Frame.map h) (frame r j d) (frame s j d) (frame_map u j d)
    simp only [map,eval,hm h r s u,ha h r s u,hb h r s u,ef,eg]

end SU8.Program
