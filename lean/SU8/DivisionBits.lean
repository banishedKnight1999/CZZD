import SU8.ReciprocalBits

/-! Exact Euclidean division, including the value at zero. The
comparison and correction operate at a common register width. -/
open SU8.Division SU8.BitCost
namespace SU8.BitNetwork
set_option maxHeartbeats 950000

variable {I : Type} {s t : Bank I} {a b : I → ℕ} {c : Wire I} {n m : ℕ}

theorem Fits.one (I : Type) (hn : 1 ≤ n) : Fits n (fun _ : I => 1) := by
  intro _
  exact Nat.one_lt_two_pow (by omega : n ≠ 0)

theorem Fits.zero (I : Type) (n : ℕ) : Fits n (fun _ : I => 0) :=
  fun _ => by dsimp;positivity

theorem adjustment (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b)
    (h : ∀ x, Valid n (a x) (b x))
    (hq : Word s (fun x => candidate n (a x) (b x))) :
    ∃ t, Run s (2*fee n) t ∧ Word t (fun x => answer n (a x) (b x)) := by
  have fa : Fits (n+n) a := fun x => (h x).bound
  have fb : Fits n b := fun x => (h x).upper
  have fq : Fits (n+n) (fun x => candidate n (a x) (b x)) :=
    fun x => ((Division.low (h x)).trans (Nat.div_le_self _ _)).trans_lt (fa x)
  have f := Fits.one I (show 1 ≤ n+n by omega)
  obtain ⟨u,e,q⟩ := add hq (number s 1) fq f
  obtain ⟨v,d,w⟩ := large_product hn q (hb.mono e) ((fq.add f).mono (by omega))
    (fb.mono (by omega))
  obtain ⟨z,g,r⟩ := le w (ha.mono (e.seq d)) ((fq.add f).mul fb) (fa.mono (by omega))
  obtain ⟨t,k,p⟩ := select r (q.mono (d.seq g)) (hq.mono ((e.seq d).seq g)) (fq.add f)
    (fq.mono (by omega))
  have := fee_le n
  refine ⟨t,(((e.seq d).seq g).seq k).pad (by omega),?_⟩
  convert p using 1
  funext x;simp [answer,adjust]

theorem divide_positive (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b)
    (fa : Fits n a) (fb : Fits n b) (hp : ∀ x, 0 < b x) :
    ∃ t, Run s ((4*rounds n+21)*fee n) t ∧ Word t (fun x => a x/b x) := by
  obtain ⟨u,e,l,r⟩ := normalizer (rounds n) ha hb (fun x => initial (fa x) (fb x) (hp x))
  have f := fun x => normal (fa x) (fb x) (hp x)
  obtain ⟨v,d,q⟩ := quotient_guess hn l r (fun x => (f x).1)
  obtain ⟨t,g,p⟩ := adjustment hn (l.mono d) (r.mono d) (fun x => (f x).1) q
  have w := Nat.mul_le_mul_left (rounds n) ((show 60*n ≤ 640*n by omega).trans (fee_le n))
  refine ⟨t,((e.seq d).seq g).pad (by unfold iterations;nlinarith),?_⟩
  convert p using 1
  funext x
  exact ((answer_eq (f x).1 (f x).2.1).trans (f x).2.2).symm

def divisionCost (n : ℕ) := (4*rounds n+22)*fee n

theorem divide_word (hn : 1 ≤ n) (ha : Word s a) (hb : Word s b)
    (fa : Fits n a) (fb : Fits n b) :
    ∃ t, Run s (divisionCost n) t ∧ Word t (fun x => a x/b x) := by
  have f := Fits.one I hn
  obtain ⟨u,e,h⟩ := le (number _ _) hb f fb
  obtain ⟨v,d,m⟩ := select h (hb.mono e) (number _ 1) fb f
  have p (x : I) : 0 < (if decide (1 ≤ b x) then b x else 1) := by
    simp only [decide_eq_true_eq];split <;> omega
  obtain ⟨z,g,q⟩ := divide_positive hn (ha.mono (e.seq d)) m fa (fb.select f _) p
  have l : Fits n (fun x => a x/(if decide (1 ≤ b x) then b x else 1)) :=
    fun x => (Nat.div_le_self _ _).trans_lt (fa x)
  obtain ⟨t,k,r⟩ := select (h.mono (d.seq g)) q (number _ 0) l (Fits.zero I n)
  have := fee_le n
  refine ⟨t,(((e.seq d).seq g).seq k).pad (by unfold divisionCost;nlinarith),?_⟩
  convert r using 1
  funext x
  by_cases hv : 1 ≤ b x
  · simp [hv]
  · simp [show b x = 0 by omega]

end SU8.BitNetwork
