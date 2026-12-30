import SU8.RecursiveScope

/-! A depth-bounded recursion pays one control allowance per level per output node.
The estimate permits an arbitrary number of calls at the next level. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
variable {r : Rule s}

theorem descent_cost {p : Pattern r.base.Key} {q : Pattern r.step.Key} {A B : ℕ → ℕ}
    (v : ∀ i u prev, Provided r.base i u prev →
      Covers (u+A (r.base.size i)) (r.value i.i 0 i.x) (p.run (r.base.env i) prev))
    (w : ∀ i u prev, Provided r.step i u prev →
      Covers (u+B (r.step.size i)) (r.value i.i (i.j+1) i.x) (q.run (r.step.env i) prev))
    (i : s.Input) (c : n ≤ r.count i) (e : r.valid i n x) :
    Covers (A (s.size i)+1+n*(B (s.size i)+width (r.count i)+2)) (r.value i n x)
      (descend (fun k => p.run (push (s.env i) k) vacant)
        (fun j k z => q.run (push (push (s.env i) k) j) z) n x) := by
  induction n generalizing x with
  | zero =>
    rw [descend]
    apply (v ⟨i,x,e⟩ 0 vacant (fun _ h => False.elim h)).extra
    change 0+A (s.size i)+1 ≤ _
    omega
  | succ j ih =>
    let u := A (s.size i)+1+j*(B (s.size i)+width (r.count i)+2)
    let y : Level r := ⟨i,j,x,c,e⟩
    rw [descend]
    apply (w y u _ (fun _ h => ih (by omega) h)).extra
    change u+B (s.size i)+(width j+2) ≤ _
    have l := width_mono (show j ≤ r.count i by omega)
    unfold u
    rw [Nat.succ_mul];omega

theorem Rule.generate (r : Rule s) (p : Num s r.count) (t : Cheap s r.count)
    (q : Num s a) (e : ∀ i, r.valid i (r.count i) (a i))
    (v : Gen r.base (fun i => r.value i.i 0 i.x))
    (w : Gen r.step (fun i => r.value i.i (i.j+1) i.x)) :
    Gen s (fun i => r.value i (r.count i) (a i)) := by
  obtain ⟨l,A,h,l₀⟩ := v
  obtain ⟨m,B,g,m₀⟩ := w
  obtain ⟨x,x₀,x₁⟩ := p.code
  obtain ⟨y,y₀,y₁⟩ := q.code
  obtain ⟨C,k,d⟩ := ((((t.mul ((p.bits).add (Cheap.lit s 2))).add x₁).add y₁).add
    (Cheap.lit s 2))
  obtain ⟨D,hD,z⟩ := t
  refine ⟨.loop x y l m,_,(h.add (hD.mul g)).add k,fun i u _ _ => ?_⟩
  rw [Pattern.run,x₀,y₀]
  apply (descent_cost (r:=r) l₀ m₀ i le_rfl (e i)).extra
  have c := d i
  have j := Nat.mul_le_mul_right (B (s.size i)) (z i)
  dsimp at c ⊢
  rw [mul_add,mul_add]
  nlinarith

end SU8.Generator
