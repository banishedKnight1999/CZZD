import SU8.SheetFrequencies

/-! Three transforms and one product per frequency recover the integer convolution.
Neither a root of unity nor a transform coefficient is supplied. -/
namespace SU8.Board
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000

variable {k m n j w : ℕ}

open SU8.BinaryTransform
variable {x : Bus} {p q : ℕ}
def spectrum (k i : ℕ) : Sheet :=
  .pipe (padBox k i) (radix (width k) (k+1) 4)

def pointwise (k : ℕ) (z : Sheet) : Sheet :=
  .pipe (.cat (2^(k+1)) (spectrum k 0) (spectrum k 1))
    (many (2^(k+1)) (cross (width k) (2^(k+1)) z))

def unscale (k : ℕ) : Sheet :=
  .pipe (radix (width k) (k+1) 4)
    (many (2^(k+1)) (fun i => lane (width k) (adjust k) (reverse (2^(k+1)) i)))

def convolution (k : ℕ) (z : Sheet) : Sheet := .pipe (pointwise k z) (unscale k)

theorem width_pos (k : ℕ) : 0 < width k := by unfold width;positivity

theorem spectrum_eval (k i : ℕ) (x : Bus) :
    ArrayOf ((spectrum k i).run x) (2^(k+1))
      (fft (k+1) (twist k) (BitNetwork.padded k (x i))) := by
  rw [spectrum,Sheet.run]
  exact radix_eval (width_pos k) _ 4 (pad_eval k i x)

theorem pointwise_eval {z : Sheet} (h : Mult (width k+1) z) (x : Bus) :
    ArrayOf ((pointwise k z).run x) (2^(k+1))
      (fun i => fft (k+1) (twist k) (BitNetwork.padded k (x 0)) i *
        fft (k+1) (twist k) (BitNetwork.padded k (x 1)) i) := by
  intro j hj
  rw [pointwise,Sheet.run,many_apply _ _ hj]
  apply cross_eval (m:=2^(k+1)) (a:=fft _ _ _) (b:=fft _ _ _) h _ _ hj
  · intro i hi
    rw [cat_first hi]
    exact spectrum_eval _ _ _ _ hi
  intro i hi
  change (Sheet.cat _ _ _).run x (2^(k+1)+i) = _
  rw [cat_second]
  exact spectrum_eval _ _ _ _ hi

theorem unscale_eval {f : ℕ → Word (width k)} (h : ArrayOf x (2^(k+1)) f) :
    ArrayOf ((unscale k).run x) (2^(k+1)) (fun j =>
      2^adjust k * fft (k+1) (twist k) f (reverse (2^(k+1)) j)) := by
  intro j hj
  rw [unscale,Sheet.run,many_apply _ _ hj]
  exact lane_eval (width_pos k) _ (radix_eval (width_pos k) _ 4 h _ (reverse_lt hj)) _

theorem convolution_eval {z : Sheet} (h : Mult (width k+1) z) (x : Bus)
    (hj : j < 2^(k+1)) :
    (convolution k z).run x j =
      coeff (2^k) (digit (2^k) (x 0)) (digit (2^k) (x 1)) j := by
  rw [convolution,Sheet.run]
  exact (unscale_eval (pointwise_eval h x) _ hj).trans
    (readout k _ _ (fun i => (digit_lt _ _ i).le) (fun i => (digit_lt _ _ i).le) hj)

end SU8.Board
