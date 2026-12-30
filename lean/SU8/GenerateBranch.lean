import SU8.WordMaker

/-! A conditional generates only the selected subtree. The comparison and the two
index evaluations are paid on both paths. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
def World.limit (s : World) (P : s.Input → Prop) : World where
  Input := {i // P i}
  Key := s.Key
  size i := s.size i.val
  env i := s.env i.val
  accept i := s.accept i.val
  prior i := s.prior i.val

theorem Cheap.limit (u : Cheap s a) (P : s.Input → Prop) :
    Cheap (s.limit P) (fun i => a i.val) := u.restrict _ (fun _ => rfl)

theorem Num.limit (u : Num s a) (P : s.Input → Prop) :
    Num (s.limit P) (fun i => a i.val) := by
  obtain ⟨x,h,e⟩ := u.code
  exact ⟨x,fun i => h i.val,e.limit P⟩

theorem Gen.limit (p : Gen s f) (P : s.Input → Prop) :
    Gen (s.limit P) (fun i => f i.val) := by
  obtain ⟨x,A,h,g⟩ := p
  exact ⟨x,A,h,fun i => g i.val⟩

theorem Gen.branch (u : Num s a) (v : Num s b)
    (p : Gen (s.limit (fun i => a i < b i)) (fun i => f i.val))
    (q : Gen (s.limit (fun i => ¬a i < b i)) (fun i => g i.val)) :
    Gen s (fun i => if a i < b i then f i else g i) := by
  obtain ⟨x,e,j⟩ := u.code
  obtain ⟨y,r,k⟩ := v.code
  obtain ⟨l,A,c,h⟩ := p
  obtain ⟨m,B,d,t⟩ := q
  obtain ⟨C,F,w⟩ := ((Cheap.lit s 2).mul (j.add k)).add (Cheap.lit s 1)
  refine ⟨.branch x y l m,_,(c.add d).add F,fun i bnd z a₁ => ?_⟩
  have g₀ : 2*(x.cost (s.env i)+y.cost (s.env i))+1 ≤ C (s.size i) := w i
  dsimp only
  rw [Pattern.run,e,r]
  by_cases o : a i < b i
  · simp only [if_pos o]
    apply (h ⟨i,o⟩ bnd z a₁).extra
    change bnd+A (s.size i)+_ ≤ bnd+(A (s.size i)+B (s.size i)+C (s.size i))
    omega
  simp only [if_neg o]
  apply (t ⟨i,o⟩ bnd z a₁).extra
  change bnd+B (s.size i)+_ ≤ bnd+(A (s.size i)+B (s.size i)+C (s.size i))
  omega

theorem Gen.ite (u : Num s a) (v : Num s b) (p : Gen s f) (q : Gen s g) :
    Gen s (fun i => if a i < b i then f i else g i) :=
  Gen.branch u v (p.limit _) (q.limit _)

theorem Gen.again (v : Num s a) (e : ∀ i, s.accept i (a i)) :
    Gen s (fun i => s.prior i (a i)) := by
  obtain ⟨x,h,u⟩ := v.code
  obtain ⟨A,r,d⟩ := u.add (Cheap.lit s 1)
  refine ⟨.again x,A,r,fun i k z w => ?_⟩
  rw [Pattern.run,h]
  exact (w _ (e i)).extra (Nat.add_le_add_left (d i) k)

end SU8.Generator
