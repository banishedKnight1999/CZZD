import SU8.TreeTransition

/-! A derivation with m instructions is realized by at most 3m transitions of the
pointer machine and at most m new cells. No encoding of a shared subtree is copied.
-/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p q r h : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j : ℕ}

def Simulates (Γ : List Cmd) (p : Cmd) (a b : Data) (m : ℕ) :=
  ∀ {u x}, Holds u x a → ∃ v y, Keeps u v ∧ Holds v y b ∧ v.size ≤ u.size + m ∧
    ∀ s, Within ⟨u,x,.start Γ p :: s⟩ ⟨v,y,s⟩ (3*m)

theorem Run.simulate (h : Run Γ p a b m) : Simulates Γ p a b m := by
  induction h with
  | src =>
    intro u x h
    exact ⟨_,_,.refl _,h,by omega,fun s => (Within.next _).pad (by decide)⟩
  | nil =>
    intro u x _
    exact ⟨_,_,.refl _,.nil,by omega,fun s => (Within.next _).pad (by decide)⟩
  | left =>
    intro u x h
    exact ⟨_,_,.refl _,h.fetch_left,by omega,fun s => (Within.next _).pad (by decide)⟩
  | right =>
    intro u x h
    exact ⟨_,_,.refl _,h.fetch_right,by omega,fun s => (Within.next _).pad (by decide)⟩
  | @pair G P _ _ _ Q _ _ _ _ l r =>
    intro u x h
    obtain ⟨v,y,e,a,w,i⟩ := l h
    obtain ⟨z,t,d,b,k,j⟩ := r (h.keep e)
    refine ⟨_,_,(e.trans d).trans (.push _ _),(a.keep d).alloc b,?_,fun s => ?_⟩
    · rw [Array.size_push];omega
    exact ((Within.next ⟨u,x,.start G (.pair P Q)::s⟩).trans
      ((i (.save G Q x::s)).trans ((Within.next _).trans
      ((j (.link y::s)).trans (Within.next _))))).pad (by omega)
  | @seq G P _ _ _ Q _ _ _ _ l r =>
    intro u x h
    obtain ⟨v,y,e,a,w,i⟩ := l h
    obtain ⟨z,t,d,b,k,j⟩ := r a
    refine ⟨_,_,e.trans d,b,by omega,fun s => ?_⟩
    exact ((Within.next ⟨u,x,.start G (.seq P Q)::s⟩).trans
      ((i (.start G Q::s)).trans (j s))).pad (by omega)
  | @yes G P _ _ _ M Q _ N R _ _ l r =>
    intro u x h
    obtain ⟨v,y,e,a,w,i⟩ := l h
    obtain ⟨z,t,d,b,k,j⟩ := r (h.keep e)
    refine ⟨_,_,e.trans d,b,by omega,fun s => ?_⟩
    have t₀ : Within ⟨v,y,.test G Q R x :: s⟩ ⟨z,t,s⟩ (3*N+1) := by
      apply Within.then_step
      simp only [step,if_neg a.nonzero]
      exact j s
    exact ((Within.next ⟨u,x,.start G (.branch P Q R)::s⟩).trans
      ((i (.test G Q R x::s)).trans t₀)).pad (by omega)
  | @no G P _ _ R _ _ Q _ _ l r =>
    intro u x h
    obtain ⟨v,y,e,a,w,i⟩ := l h
    obtain ⟨z,t,d,b,k,j⟩ := r (h.keep e)
    refine ⟨_,_,e.trans d,b,by omega,fun s => ?_⟩
    have := a.is_nil
    subst y
    exact ((Within.next ⟨u,x,.start G (.branch P Q R)::s⟩).trans
      ((i (.test G Q R x::s)).trans ((Within.next _).trans (j s)))).pad (by omega)
  | recur _ l | call _ l | up _ l =>
    intro u x h
    obtain ⟨v,y,e,a,w,i⟩ := l h
    refine ⟨v,y,e,a,by omega,fun s => ?_⟩
    obtain ⟨j,he,le⟩ := i s
    exact ⟨j+1,he,by omega⟩

theorem Exec.simulate (h : Exec Γ p a b m) : Simulates Γ p a b m := by
  obtain ⟨_,r,k⟩ := h
  intro u x h
  obtain ⟨v,y,e,a,w,i⟩ := r.simulate h
  exact ⟨v,y,e,a,by omega,fun s => (i s).pad (by omega)⟩

end SU8.RAM
