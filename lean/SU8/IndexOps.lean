import SU8.IndexCode

/-! The public arithmetic remains polylogarithmic when the operands and outputs
occupy polylogarithmically many bits. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
theorem Arith.upper (o : Arith) (x y : ℕ) :
    o.cost x y ≤ 256*volume o x y*volume o x y := by
  cases o <;> simp only [cost] <;> unfold volume <;> nlinarith

theorem Num.combine (p : Num s a) (q : Num s b) (o : Arith)
    (t : Cheap s (fun i => width (o.val (a i) (b i)))) :
    Num s (fun i => o.val (a i) (b i)) := by
  obtain ⟨x,h,u⟩ := p.code
  obtain ⟨y,g,v⟩ := q.code
  have w : Cheap s (fun i => volume o (a i) (b i)) :=
    ((p.bits.add q.bits).add t).add (Cheap.lit s 1)
  refine ⟨.bin o x y,fun i => by rw [Ix.eval,h,g],?_⟩
  apply ((u.add v).add (((Cheap.lit s 256).mul w).mul w)).weaken
  intro i
  rw [Ix.cost,h,g]
  exact Nat.add_le_add_left (Arith.upper o _ _) _

theorem Num.congr (p : Num s a) (e : ∀ i, a i = b i) : Num s b := funext e ▸ p

theorem Num.add (p : Num s a) (q : Num s b) : Num s (fun i => a i+b i) :=
  p.combine q .plus (((p.bits.add q.bits).add (Cheap.lit s 2)).weaken
    fun i => width_sum (a i) (b i))

theorem Num.sub (p : Num s a) (q : Num s b) : Num s (fun i => a i-b i) :=
  p.combine q .minus (p.bits.weaken fun _ => width_mono (Nat.sub_le _ _))

theorem Num.mul (p : Num s a) (q : Num s b) : Num s (fun i => a i*b i) :=
  p.combine q .times (((p.bits.add q.bits).add (Cheap.lit s 1)).weaken
    fun i => width_product (a i) (b i))

theorem Num.div (p : Num s a) (q : Num s b) : Num s (fun i => a i/b i) :=
  p.combine q .div (p.bits.weaken fun _ => width_mono (Nat.div_le_self _ _))

theorem Num.mod (p : Num s a) (q : Num s b) : Num s (fun i => a i%b i) :=
  p.combine q .rem (p.bits.weaken fun _ => width_mono (Nat.mod_le _ _))

theorem Num.log (p : Num s a) : Num s (fun i => Nat.log 2 (a i)) :=
  p.combine (Num.lit s 0) .logarithm
    (p.bits.weaken fun _ => width_mono (Nat.log_le_self _ _))

theorem Num.pow (p : Num s a) (t : Cheap s a) : Num s (fun i => 2^a i) := by
  apply p.combine (Num.lit s 0) .exponent
  apply (t.add (Cheap.lit s 1)).weaken
  intro i
  rw [width,Arith.val,Nat.log_pow (by decide)]

theorem Num.length (p : Num s a) : Num s (fun i => width (a i)) :=
  p.log.add (Num.lit s 1)

end SU8.Generator
