import SU8.SignStage
import SU8.InputStage
import SU8.ProxyProgram

/-! Integer operations for the complete proxy, including grid
selection, the Cayley transform and determinant correction. -/
open Matrix SU8.RootIsolation
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {α : Type} {u v : Val S G} {p : S.Shape → ℕ}

variable {n : ℕ} {M L : Val S (Proxy.Mat G n)}
  {f : Val S (Fin (n+1) → G)} {t : Val S (Fin (n+1) → Bool)}

theorem GM.polyX (h : GM S M) (g : GM S L) (e : Gaussian S u) :
    GM S (fun i x => Proxy.polyX (u i x) (M i x) (L i x)) :=
  (g.mul h).add ((g.sub h).smul e)

theorem GM.polyN {D : Val S (Proxy.Mat G n)}
    (h : GM S M) (g : GM S L) (d : GM S D) (e : Gaussian S u) :
    GM S (fun i x => Proxy.polyN (u i x) (D i x) (M i x) (L i x)) := by
  have q := h.polyX g e
  have s := (h.mul q.adjugate).mul g
  have y := (GM.const S (1:Proxy.Mat G n)).smul q.det
  have w := d.mul ((s.add s).sub y)
  unfold Proxy.polyN
  apply w.mul
  apply GM.diagonal
  intro j
  by_cases v : j = Fin.last n
  · simpa only [if_pos v] using d.det.mul q.det
  · simpa only [if_neg v] using (h.polyX g e.neg).det

open SU8.Reply
variable {R : Val S Input}

structure Reads (S : Stage) (p : S.Shape → ℕ) (R : Val S Input) : Prop where
  saved : GM S (fun i x => Reply.saved (p i) (R i x))

theorem Reads.grid (h : Reads S p R) (e : Linear S p) :
    GM S (fun i x => Reply.L (p i) (Reply.saved (p i) (R i x))) :=
  fun j k => ⟨(h.saved j k).re.adjust e _,(h.saved j k).im.adjust e _⟩

theorem Reads.signs (h : Reads S p R) (e : Linear S p) :
    GM S (fun i x => Proxy.signs G (signsOf (p i) (Reply.saved (p i) (R i x)))) :=
  GM.signs (t:=fun i x => signsOf (p i) (Reply.saved (p i) (R i x))) ((h.grid e).pick e)

theorem Reads.chart (h : Reads S p R) (e : Linear S p) :
    GM S (fun i x => Reply.B (p i) (Reply.saved (p i) (R i x))) :=
  ((GM.const S (1:Proxy.Mat G 7)).smul (e.add (Linear.const S 54)).complex).add
    ((h.signs e).mul (h.grid e))

theorem GM.numerG (h : GM S M) (g : GM S (fun i x => Proxy.signs G (t i x)))
    (e : Linear S p) : GM S (fun i x => Proxy.numerG (p i) (t i x) (M i x)) := by
  unfold Proxy.numerG
  exact h.polyN h.dagger g (e.add (Linear.const S 54)).complex

theorem GM.denomG (h : GM S M) (e : Linear S p) :
    Z S (fun i x => Proxy.denomG (p i) (M i x)) := by
  unfold Proxy.denomG
  exact (h.polyX h.dagger (e.add (Linear.const S 54)).complex).det.norm

theorem Reads.numerator (h : Reads S p R) (e : Linear S p) :
    GM S (fun i x => Reply.num (p i) (Reply.saved (p i) (R i x))) :=
  by
    unfold Reply.num
    exact (h.chart e).numerG (t:=fun i x => signsOf (p i) (Reply.saved (p i) (R i x))) (h.signs e) e

theorem Reads.denominator (h : Reads S p R) (e : Linear S p) :
    Z S (fun i x => Reply.den (p i) (Reply.saved (p i) (R i x))) :=
  by
    unfold Reply.den
    exact (h.chart e).denomG e

theorem Reads.vector (h : Reads S p R) (e : Linear S p) (j : ProxyProgram.Index) :
    Z S (fun i x => ProxyProgram.vector (p i) (R i x) j) := by
  rcases j with _|⟨j,k,_|_⟩
  · exact h.denominator e
  · exact (h.numerator e j k).re
  · exact (h.numerator e j k).im

end SU8.Circuit
