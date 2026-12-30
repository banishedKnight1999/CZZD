import SU8.RegisterSyntax

/-! All intermediate results are words of the declared width. Exactness arguments
will show where truncation is inactive. -/
namespace SU8.Program
set_option maxHeartbeats 950000
set_option maxRecDepth 9000

variable {P Q : Type}
variable {l : Limits} {x y : ℕ}

theorem Limits.small (l : Limits) (v : ℕ) : l.clip v < 2^l.width :=
  Nat.mod_lt _ (by positivity)

theorem Limits.fix (h : x < 2^l.width) : l.clip x = x :=
  Nat.mod_eq_of_lt h

theorem Op.short (op : Op) (l : Limits) (x y : ℕ) :
    op.apply l x y < 2^l.width := by
  cases op <;> try exact l.small _
  simp only [Op.apply]
  split
  next h => exact Nat.pow_lt_pow_right (by omega) h
  · positivity

theorem Op.agrees (op : Op) (h : op.act x y < 2^l.width) :
    op.apply l x y = op.act x y := by
  cases op <;> try exact Limits.fix h
  change 2^x < 2^l.width at h
  have e : x < l.width :=
    lt_of_not_ge (fun r => not_lt.mpr (Nat.pow_le_pow_right (by decide) r) h)
  simp [Op.apply,e,Op.act]

theorem Tree.fits (l : Limits) {P : Type} (r : P → ℕ) (t : Tree P) :
    t.eval l r < 2^l.width := by
  induction t with
  | lit | size | load => rw [eval];exact l.small _
  | bin => rw [eval];exact Op.short _ _ _ _
  | mux _ _ _ _ a b =>
    rw [eval]
    split
    · exact a r
    exact b r
  | «repeat» v m a b f g _ ha hb hf hg =>
    rw [eval]
    generalize min (m.eval l r) l.count = k
    have e : ∀ j,
        let z := steps (fun i u => f.eval l (frame r i u)) (fun i u => g.eval l (frame r i u))
          (a.eval l r,b.eval l r) j
        z.1 < 2^l.width ∧ z.2 < 2^l.width := by
      rintro (_|i)
      · exact ⟨ha r,hb r⟩
      exact ⟨hf _,hg _⟩
    cases v
    · exact (e k).1
    exact (e k).2

end SU8.Program
