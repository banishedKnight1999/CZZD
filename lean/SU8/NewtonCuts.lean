import SU8.NewtonVariants

/-! Only approximate derivative roots are available. Shift each
centre three grid units in both directions. Either a point in the
new list already works, or two cuts enclose the target root and
exclude every root covered by the prior list. -/
open Finset Set
namespace SU8.Newton
set_option maxHeartbeats 1000000

def cuts (l : List ℤ) (m : ℤ) := -m :: m :: l.flatMap (fun x => [x,x-3,x+3])

theorem cuts_mem {l : List ℤ} {x : ℤ} (h : x ∈ l) (m : ℤ) :
    x ∈ cuts l m ∧ x-3 ∈ cuts l m ∧ x+3 ∈ cuts l m := by
  have e (y : ℤ) (hy : y ∈ [x,x-3,x+3]) : y ∈ cuts l m :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,h,hy⟩))
  exact ⟨e _ (by simp),e _ (by simp),e _ (by simp)⟩

theorem avoid {l : List ℤ} {m a b : ℤ} {r : ℝ} (miss : ¬ Covers (cuts l m) r)
    (lo : ∀ x ∈ cuts l m, (x:ℝ) < r → x ≤ a)
    (hi : ∀ x ∈ cuts l m, r < x → b ≤ x) :
    ∀ y ∈ Icc (a:ℝ) b, ¬ Covers l y := by
  rintro y ⟨ha,hb⟩ ⟨x,hx,he⟩
  obtain ⟨h₀,h₁,h₂⟩ := cuts_mem hx m
  have no (w : ℤ) (hw : w ∈ cuts l m) : 2 < |(w:ℝ)-r| :=
    lt_of_not_ge (fun k => miss ⟨w,hw,k⟩)
  have h := no x h₀
  have u := no (x-3) h₁
  have v := no (x+3) h₂
  push_cast at u v
  rcases lt_abs.mp h with t|t
  · have hs : r < ((x-3:ℤ):ℝ) := by
      push_cast;rcases lt_abs.mp u with w|w <;> linarith
    have hg : (b:ℝ) ≤ ((x-3:ℤ):ℝ) := by exact_mod_cast hi _ h₁ hs
    push_cast at hg
    linarith [abs_le.mp he]
  · have hs : ((x+3:ℤ):ℝ) < r := by
      push_cast;rcases lt_abs.mp v with w|w <;> linarith
    have hg : ((x+3:ℤ):ℝ) ≤ a := by exact_mod_cast lo _ h₂ hs
    push_cast at hg
    linarith [abs_le.mp he]

theorem enclosing {l : List ℤ} {m : ℤ} {r : ℝ} (hr : |r| < m)
    (miss : ¬ Covers (cuts l m) r) :
    ∃ a ∈ cuts l m, ∃ b ∈ cuts l m, -m ≤ a ∧ b ≤ m ∧ (a:ℝ) < r ∧ r < b ∧
      ∀ y ∈ Icc (a:ℝ) b, ¬ Covers l y := by
  classical
  let f := (cuts l m).toFinset
  let s := f.filter (fun x : ℤ => (x:ℝ) < r)
  let t := f.filter (fun x : ℤ => r < (x:ℝ))
  have hl : -m ∈ s := mem_filter.mpr
    ⟨List.mem_toFinset.mpr (by simp [cuts]),by rw [Int.cast_neg];exact (abs_lt.mp hr).1⟩
  have hh : m ∈ t := mem_filter.mpr
    ⟨List.mem_toFinset.mpr (by simp [cuts]),(abs_lt.mp hr).2⟩
  have u : s.Nonempty := ⟨_,hl⟩
  have v : t.Nonempty := ⟨_,hh⟩
  obtain ⟨ha,la⟩ := mem_filter.mp (s.max'_mem u)
  obtain ⟨hb,lb⟩ := mem_filter.mp (t.min'_mem v)
  refine ⟨s.max' u,List.mem_toFinset.mp ha,t.min' v,List.mem_toFinset.mp hb,
    le_max' _ _ hl,min'_le _ _ hh,la,lb,avoid miss ?_ ?_⟩
  · intro x hx h
    exact le_max' s x (mem_filter.mpr ⟨List.mem_toFinset.mpr hx,h⟩)
  · intro x hx h
    exact min'_le t x (mem_filter.mpr ⟨List.mem_toFinset.mpr hx,h⟩)

end SU8.Newton
