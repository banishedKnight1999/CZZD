import SU8.DiskStage
import SU8.RealField

/-! A finite table of all ordered real roots of a fixed-degree
integer polynomial. Unused entries return zero. -/
open Polynomial SU8.BitCost
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {r s t : Val S ℝ} {p : Val S ℤ[X]} {l k : S.Shape → ℕ}

attribute [local instance] alg
open SU8.RootFamily

open SU8.RootIsolation

open SU8.IsolationDisk
variable {n : ℕ}

def realDisks (n v : ℕ) (p : ℤ[X]) := byReal (RootIsolation.isolate n v p)
def slot (n v : ℕ) (p : ℤ[X]) (j : ℕ) :=
  let u := realDisks n v p
  if h : j < u.length then (label p u[j]).re else 0

theorem slots (h : Poly S p) (b : Linear S l) (e : ∀ i x, Data n (l i) (p i x))
    (hn : 1 ≤ n) :
    ∀ j, A S (fun i x => slot n (l i) (p i x) j) := by
  intro j
  let d : Val S (List Disk) := fun i x => realDisks n (l i) (p i x)
  have a : Rows S (Produced S p n l) d := h.ordered b n
  have u := (N.const S j).lt a.length
  have hd (i : S.Shape) (x : S.In i) (v : j < (d i x).length) :
      Isolates (p i x) (d i x)[j] (label (p i x) (d i x)[j]) ∧
        (label (p i x) (d i x)[j]).im = 0 := by
    have t := (e i x).complete hn
    have g : 0 < (p i x).natDegree := by rw [(e i x).degree];exact hn
    have w := (kept t g _).mp (show (d i x)[j] ∈ d i x from List.getElem_mem v)
    exact ⟨t.valid _ w.1,w.2⟩
  constructor
  · apply (h.shift).root (fun i x => mul_ne_zero X_ne_zero (e i x).nonzero)
    intro i x
    change value _ (if v : j < (d i x).length then (label (p i x) (d i x)[j]).re else 0) = 0
    split
    next v =>
      obtain ⟨q,k⟩ := hd i x v
      have r := q.root
      rw [← real_axis k,real_zero] at r
      rw [value,eval₂_mul];exact mul_eq_zero_of_right _ r
    next => simp [value]
  intro k g
  obtain ⟨y,w,t⟩ := a.entry (Produced.closed S p n l)
    (u:=fun i x => disk n (l i) (p i x) default)
    ⟨_,Gaussian.const S default,fun _ _ => rfl⟩ j
  have c := h.digits b w g n
  refine ⟨_,Z.ite u c (Z.const S 0),fun i x => ?_⟩
  change Near (if v : j < (d i x).length then (label (p i x) (d i x)[j]).re else 0)
    (if decide (j < (d i x).length) then _ else _) _
  by_cases v : j < (d i x).length
  · rw [dif_pos v,if_pos (decide_eq_true v)]
    have r := (hd i x v).1.refine (k i)
    have f := t i x
    dsimp only at f
    rw [List.getElem?_eq_getElem v,Option.getD_some] at f
    rw [show (d i x)[j].centre = _ from congrArg Disk.centre f] at r
    simpa only [Near,tick,disk,IntegerProbe.stream,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,
      Rat.cast_ofNat] using r
  · simp [v,Near,(tick_pos _).le]

theorem slot_hit {v : ℕ} {p : ℤ[X]} (d : Data n v p) (hn : 1 ≤ n)
    {y : ℝ} (e : value p y = 0) :
    ∃ j, j < (realDisks n v p).length ∧ slot n v p j = y := by
  have t := d.complete hn
  have g : 0 < p.natDegree := by rw [d.degree];exact hn
  obtain ⟨u,r,h⟩ := t.covers _ ((real_zero _ _).mpr e)
  have m : u ∈ realDisks n v p := (kept t g _).mpr ⟨r,by rw [h];rfl⟩
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp m
  exact ⟨j,hj,by simp only [slot,dif_pos hj,e,h,Complex.ofReal_re]⟩

end SU8.Circuit
