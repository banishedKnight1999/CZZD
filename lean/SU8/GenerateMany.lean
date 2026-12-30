import SU8.IndexScope

/-! Expand an indexed sequence. The cost of maintaining a counter is paid by each
generated row. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem batch_ok {u d : ℕ} {z : ℕ → Sheet} {r : ℕ → Built}
    (h : ∀ i, i < d → Covers u (z i) (r i)) (j : ℕ) (e : j+n ≤ d) :
    Covers (u+(width d+width d+4)) (spread z n j) (batch r n j) := by
  induction n generalizing j with
  | zero => simp [Covers,spread,batch,Sheet.fee];omega
  | succ n ih =>
    have p := h j (by omega)
    have q := ih (j+1) (by omega)
    let t := u+(width d+width d+4)
    have c : u+(width n+width j+4) ≤ t :=
      Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.add_le_add (width_mono (by omega)) (width_mono (by omega))) _) _
    have l := (p.extra c).2
    rw [spread,batch]
    refine ⟨by simp only [Built.cat,p.1,q.1],?_⟩
    have a := Nat.add_le_add l q.2
    change (r j).time + (width n+width j+4) + _ ≤ t*((z j).fee+1) + t*(_+1) at a
    rw [← mul_add] at a
    rw [Sheet.fee,show max 1 1 = 1 by decide,
      show (z j).fee+(spread z n (j+1)).fee+1+1 =
        (z j).fee+1+((spread z n (j+1)).fee+1) by omega]
    exact le_trans (le_of_eq (by simp only [Built.cat];ac_rfl)) a

theorem Gen.many (u : Num s a) {z : s.Input → ℕ → Sheet}
    (p : Gen (s.each a) (fun i => z i.1 i.2.val)) :
    Gen s (fun i => Board.many (a i) (z i)) := by
  obtain ⟨x,A,h,v⟩ := p
  obtain ⟨y,e,t⟩ := u.code
  obtain ⟨B,q,w⟩ := (((u.bits.add u.bits).add (Cheap.lit s 4)).add t).add (Cheap.lit s 1)
  refine ⟨.many y x,_,h.add q,fun i k r g => ?_⟩
  have d (j : ℕ) (l : j < a i) : Covers (k+A (s.size i)) (z i j)
      (x.run (push (s.env i) j) r) := v ⟨i,⟨j,l⟩⟩ k r g
  rw [Pattern.run,e]
  apply (batch_ok (n:=a i) d 0 (by omega)).extra
  have b := w i
  dsimp at b ⊢
  omega

end SU8.Generator
