import SU8.Grid
import SU8.Selection
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
/-! Proof of the zero principle in dimensions (2,1). A compactness
argument gives a fine grid with one fixed sign per cube. The signs
at exact zeros are chosen only to respect the boundary identifications. -/
noncomputable section
namespace SU8.Zero
open SU8.Selection SU8.Compatibility SU8.Grid Set Metric Real
abbrev D := ℝ × ℝ × ℝ
def box : Set D := Icc (0,0,0) (2,1,1)

def tick (n i : ℕ) : ℝ := (i:ℝ) / n
def point (n i j k : ℕ) : D := (tick n i, tick n j, tick n k)
def mesh (l : D → Label) (n : ℕ) : Paint := fun i j k => l (point n i j k)

theorem tick_one {n : ℕ} (hn : 0 < n) : tick n n = 1 :=
  div_self (Nat.cast_ne_zero.mpr hn.ne')
theorem tick_shift {n : ℕ} (hn : 0 < n) (i : ℕ) : tick n (n+i) = 1 + tick n i := by
  unfold tick; rw [Nat.cast_add,add_div,div_self (Nat.cast_ne_zero.mpr hn.ne')]
theorem tick_zero (n : ℕ) : tick n 0 = 0 := by simp [tick]
theorem tick_pos (n i : ℕ) : 0 ≤ tick n i := by unfold tick; positivity
theorem tick_le {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : tick n i ≤ 1 := by
  apply (div_le_iff₀ (show 0 < (n:ℝ) by positivity)).mpr
  rw [one_mul]; exact_mod_cast hi

theorem tick_mem {n i j k : ℕ} (hn : 0 < n) (hi : i < n+n) (hj : j < n) (hk : k < n) :
    point n i j k ∈ box := by
  have hu : tick n i ≤ 2 := by
    apply (div_le_iff₀ (show 0 < (n:ℝ) by positivity)).mpr
    rw [two_mul]; exact_mod_cast hi.le
  exact ⟨⟨tick_pos _ _,tick_pos _ _,tick_pos _ _⟩,hu,tick_le hn hj.le,tick_le hn hk.le⟩

theorem tick_dist {n a : ℕ} (i : ℕ) (ha : a ≤ 1) :
    dist (tick n (i+a)) (tick n i) ≤ 1 / (n:ℝ) := by
  rw [Real.dist_eq,tick,tick,Nat.cast_add,add_div,add_sub_cancel_left,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity)

abbrev Channel := {t : Label → F // t = Label.p ∨ t = Label.q ∨ t = Label.r}
def region (l : D → Label) (q : Channel × F) := interior {x | q.1.val (l x) = q.2}

/-- An open sign cover is impossible under the three seam conditions. -/
theorem no_cover (l : D → Label) (h : ∀ n : ℕ, 0 < n → Seam (mesh l n) n)
    (hc : box ⊆ ⋃ q, region l q) : False := by
  obtain ⟨δ,hδ,hsub⟩ := lebesgue_number_lemma_of_metric
    (show IsCompact box from isCompact_Icc) (c:=region l) (fun _ => isOpen_interior) hc
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have step : 1 / (n:ℝ) < δ := by simpa [n] using hm
  apply obstruction (h n hn)
  intro i hi j hj k hk
  obtain ⟨⟨t,s⟩,ht⟩ := hsub (point n i j k) (tick_mem hn hi hj hk)
  refine ⟨t.val,t.property,?_⟩
  intro a b c ha hb hc'
  have hdist : point n (i+a) (j+b) (k+c) ∈ ball (point n i j k) δ := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨lt_of_le_of_lt (tick_dist i ha) step,lt_of_le_of_lt (tick_dist j hb) step,
      lt_of_le_of_lt (tick_dist k hc') step⟩
  have he : t.val (l (point n (i+a) (j+b) (k+c))) = s := (show region l (t,s) ⊆ {x | t.val (l x) = s} from interior_subset) (ht hdist)
  have h0 : t.val (l (point n i j k)) = s := (show region l (t,s) ⊆ {x | t.val (l x) = s} from interior_subset) (ht (mem_ball_self hδ))
  exact he.trans h0.symm

def hemi (u v : ℝ) : S2 :=
  ⟨![cos (π*u) * cos (π/2*v),sin (π*u) * cos (π/2*v),sin (π/2*v)],by
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,mul_pow]
    rw [← add_assoc,← add_mul,Real.cos_sq_add_sin_sq,one_mul,Real.cos_sq_add_sin_sq]⟩

def arc (s : ℝ) : S1 :=
  ⟨⟨cos (π*s),sin (π*s)⟩,by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [← pow_two,Real.cos_sq_add_sin_sq,Real.sqrt_one]⟩
def param (x : D) : Axes := (hemi x.1 x.2.1,arc x.2.2)

theorem continuous_param : Continuous param := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [hemi] <;> fun_prop
  · apply Continuous.subtype_mk
    have rew (a b : ℝ) : (⟨a,b⟩ : ℂ) = (a:ℂ) + b * Complex.I := by
      apply Complex.ext <;> simp
    simp only [arc,rew]
    fun_prop

theorem hemi_period (v : ℝ) : hemi (1+1) v = hemi 0 v := by
  apply Subtype.ext
  rw [show (1:ℝ)+1 = 2 by norm_num]
  simp [hemi,mul_comm π 2]

theorem hemi_pole (u : ℝ) : hemi u 1 = hemi 0 1 := by
  apply Subtype.ext
  simp [hemi]

theorem equator_flip (u s : ℝ) :
    param (1+u,0,s) = revX (param (u,0,s)) := by
  ext i
  · fin_cases i <;> simp [param,revX,hemi,mul_add,add_comm π (π*u),cos_add_pi,sin_add_pi]
  · rfl

theorem arc_flip (u v : ℝ) :
    param (u,v,1) = revY (param (u,v,0)) := by
  ext <;> simp [param,revY,arc]
  apply Complex.ext <;> simp

def bit (x : ℝ) (b : F) : F := if x > 0 then 1 else if x < 0 then 0 else b
theorem bit_flip (x : ℝ) (b : F) : bit (-x) (b+1) = bit x b + 1 := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · simp [bit,hx,not_lt.mpr hx.le]
  · simp [bit]
  · simp [bit,hx,not_lt.mpr hx.le,twice]

def tie (u v : ℝ) : F :=
  if v = 1 then 0 else if u < 1 ∨ 2 ≤ u then 0 else 1
def endTie (s : ℝ) : F := if s = 0 then 0 else 1

theorem tie_shift {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ 1) :
    tie (1+u) 0 = tie u 0 + 1 := by
  rcases hu.eq_or_lt with rfl|h
  · norm_num [tie,twice]
  · have hn : ¬ (1+u < 1 ∨ 2 ≤ 1+u) := by
      rintro (q|q) <;> linarith
    simp only [tie,zero_ne_one,if_false,hn,h,true_or,if_true,zero_add]

def color (h : Axes → ℂ) (g : Axes → ℝ) (u : D) : Label :=
  ⟨bit (h (param u)).re (tie u.1 u.2.1),
   bit (h (param u)).im (tie u.1 u.2.1),
   bit (g (param u)) (endTie u.2.2)⟩

theorem seams (h : Axes → ℂ) (g : Axes → ℝ)
    (ha : ∀ x, h (revX x) = -h x) (hb : ∀ x, h (revY x) = h x)
    (ga : ∀ x, g (revX x) = g x) (gb : ∀ x, g (revY x) = -g x)
    (n : ℕ) (hn : 0 < n) : Seam (mesh (color h g) n) n := by
  constructor
  · intro j k
    have eq (v : ℝ) : tie (1+1) v = tie 0 v := by norm_num [tie]
    simp only [mesh,point,tick_shift hn,tick_one hn,tick_zero,color,eq,param,hemi_period]
  · intro i k
    have eq (u : ℝ) : tie u 1 = 0 := by simp [tie]
    simp only [mesh,point,tick_one hn,tick_zero,color,eq,param,hemi_pole]
  · intro i hi k
    simp only [mesh,point,tick_shift hn,tick_zero,color,eq_self_iff_true,
      equator_flip,ha,ga,Complex.neg_re,Complex.neg_im,tie_shift (tick_pos n i) (tick_le hn hi),
      bit_flip,sx]
  · intro i j
    have et : endTie 1 = endTie 0 + 1 := by simp [endTie]
    simp only [mesh,point,tick_one hn,tick_zero,color,arc_flip,hb,gb,et,bit_flip,sy]

theorem local_bit (l : D → Label) (t : Channel) (v : D → ℝ) (b : D → F)
    (he : ∀ x, t.val (l x) = bit (v x) (b x)) (hv : Continuous v)
    {x : D} (hx : v x ≠ 0) : x ∈ ⋃ q, region l q := by
  apply mem_iUnion.mpr
  rcases lt_or_gt_of_ne hx with hn|hp
  · refine ⟨(t,0),?_⟩
    apply interior_maximal _ (isOpen_lt hv (continuous_const (y := (0:ℝ)))) hn
    intro y hy
    change t.val (l y) = 0
    have hy' : v y < 0 := hy
    simp [he,bit,hy',not_lt.mpr hy'.le]
  · refine ⟨(t,1),?_⟩
    apply interior_maximal _ (isOpen_lt (continuous_const (y := (0:ℝ))) hv) hp
    intro y hy
    change t.val (l y) = 1
    have hy' : 0 < v y := hy
    simp [he,bit,hy']

/-- The product-of-spheres zero lemma for the exact representation in (2.6). -/
theorem zero_principle : ZeroPrinciple revX revY := by
  intro h g ch cg ha hb ga gb
  by_contra bad
  apply no_cover (color h g) (seams h g ha hb ga gb)
  intro x _
  by_cases a : (h (param x)).re = 0
  · by_cases b : (h (param x)).im = 0
    · have c : g (param x) ≠ 0 := by
        intro hx
        exact bad ⟨param x,Complex.ext a b,hx⟩
      exact local_bit _ ⟨Label.r,Or.inr (Or.inr rfl)⟩ _ (fun u => endTie u.2.2)
        (fun _ => rfl) (cg.comp continuous_param) c
    · exact local_bit _ ⟨Label.q,Or.inr (Or.inl rfl)⟩ _ (fun u => tie u.1 u.2.1)
        (fun _ => rfl) (Complex.continuous_im.comp (ch.comp continuous_param)) b
  · exact local_bit _ ⟨Label.p,Or.inl rfl⟩ _ (fun u => tie u.1 u.2.1)
      (fun _ => rfl) (Complex.continuous_re.comp (ch.comp continuous_param)) a

end SU8.Zero
