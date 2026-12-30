import SU8.IsolationStage
import SU8.Reply
import SU8.InputCost

/-! Reading and rounding the rational input. The two divisions
implement the quotient, the remainder and the parity tie break. -/
open SU8.PaperInput SU8.Reply
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

structure Readable (S : Stage) (q : Val S ℚ) : Prop where
  num : Z S (fun i x => (q i x).num)
  den : N S (fun i x => (q i x).den)

variable {q : Val S ℚ} {p : S.Shape → ℕ}

theorem Z.even (h : Z S z) (g : Z S w) :
    Z S (fun i x => divEven (z i x) (w i x)) := by
  have t := Z.const S 2
  have r := t.mul (h.mod g)
  have l := h.div g
  have v := (r.lt g).or ((r.eq g).and ((l.mod t).eq (Z.const S 0)))
  apply (Z.ite v l (l.add (Z.const S 1))).congr
  intro i x;simp only [divEven,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem Readable.read (h : Readable S q) (e : Linear S p) :
    Z S (fun i x => PaperInput.read (p i) (q i x)) :=
  (((e.add (Linear.const S 44)).integer).mul h.num).even h.den.cast

theorem Z.residue (h : Z S z) (g : Z S w) :
    Z S (fun i x => PaperInput.residue (z i x) (w i x)) :=
  g.add ((((h.sub g).add (Z.const S 504)).mod (Z.const S 1009)).sub (Z.const S 504))

theorem Z.adjust (h : Z S z) (e : Linear S p) (s : Proxy.F) :
    Z S (fun i x => Reply.adjust (p i) s (z i x)) := by
  have u := ((e.add (Linear.const S 54)).pow.mul (N.const S s.val)).mod (N.const S 1009)
  apply (u.cast.residue ((Z.const S 1024).mul h)).congr
  intro i x
  unfold Reply.adjust
  have v : (2:Proxy.F)^(p i+54)*s = (((2^(p i+54)*s.val:ℕ)):Proxy.F) := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val]
  rw [v,ZMod.val_natCast]

end SU8.Circuit
