import SU8.InputLayout
import SU8.SheetWires
import SU8.FinitePorts

/-! Input pins refer to the raw rational matrix and no other argument. Only the
public dimensions and literal bits are hardwired. -/
open SU8.Net SU8.Board SU8.Program SU8.Wiring SU8.Circuit SU8.Reply
namespace SU8.UniformCompiler
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {L p k n : ℕ}
def feed (L p : ℕ) : InputKey → Line (Address L)
  | .length => fixed _ (L+p) L
  | .prec => fixed _ (L+p) p
  | .entry i j b q =>
    tab (L+1) (fun d => if h : d < L+1 then .port (i,j,b,q,⟨d,h⟩) else .lit false)

def inputs (L p : ℕ) : Archive (Address L) :=
  Array.ofFn (fun i : Fin 386 => feed L p (keyAt (385-i.val)))

def registers (L p : ℕ) (R : Input) : Bus :=
  fun i => if i < 386 then
    cut (if i < 2 then L+p else L+1) (source L p R (keyAt i)) else 0

theorem get_input (L p i : ℕ) :
    peek (inputs L p) i = if i < 386 then feed L p (keyAt i) else blank _ := by
  have sz : (inputs L p).size = 386 := by simp [inputs]
  rw [peek,sz]
  by_cases e : i < 386
  · have h : 385-i < (inputs L p).size := by omega
    rw [if_pos e,if_pos e,Array.getElem?_eq_getElem h,Option.getD_some]
    simp [inputs,show 385-(385-i) = i by omega]
  rw [if_neg e,if_neg e]

theorem feed_eval (L p : ℕ) (R : Input) (i : ℕ) :
    Bits (ports R) (start _) (feed L p (keyAt i))
      (cut (if i < 2 then L+p else L+1) (source L p R (keyAt i))) := by
  match i with
  | 0 => exact fixed_eval _ _ _
  | 1 => exact fixed_eval _ _ _
  | i+2 =>
    rw [if_neg (by omega),keyAt,feed]
    apply tab_eval
    intro d h
    rw [dif_pos h]
    exact port _ _

theorem inputs_eval (L p : ℕ) (R : Input) :
    Stores (ports R) (start _) (inputs L p) (registers L p R) := by
  intro i
  rw [get_input,registers]
  split
  · exact feed_eval _ _ _ _
  · exact blank_eval _

theorem ready {R : Input} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (h : ∀ i j, PaperInput.fits L (R i j).1 ∧ PaperInput.fits L (R i j).2) :
    Ready ⟨L+p,k⟩ layout (source L p R) (registers L p R) := by
  intro q
  have e : location q < 386 := layout.fits q
  rw [registers,show layout.index q = location q by rfl,if_pos e,keyAt_location,Limits.width]
  have u : L+p ≤ k*(L+p) := Nat.le_mul_of_pos_left _ hk
  cases q with
  | length =>
    have t : L < 2^(L+p) := (Nat.le_add_right _ _).trans_lt Nat.lt_two_pow_self
    exact (cut_eq t).trans (cut_mono t u).symm
  | prec =>
    have t : p < 2^(L+p) := (Nat.le_add_left _ _).trans_lt Nat.lt_two_pow_self
    exact (cut_eq t).trans (cut_mono t u).symm
  | entry i j b s =>
    have t : source L p R (.entry i j b s) < 2^(L+1) := by
      rw [source]
      exact (component_bound (L:=L) (by split;exact (h i j).2;exact (h i j).1) s).trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    rw [if_neg (by rw [location];omega)]
    exact (cut_eq t).trans (cut_mono t (by omega : L+1 ≤ k*(L+p))).symm

end SU8.UniformCompiler
