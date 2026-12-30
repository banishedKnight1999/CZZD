import SU8.RightDef

open Matrix SU8.Word SU8.Cartan SU8.Junction
open scoped Kronecker
noncomputable section
namespace SU8.RightAlignment
set_option maxHeartbeats 1000000

def norm4 (v : Col) := Real.sqrt (dot v v)
def normalize4 (v : Col) : Col := fun i => v i / norm4 v

theorem normalize4_spec {v : Col} (h : v ≠ 0) :
    norm4 v ≠ 0 ∧ dot (normalize4 v) (normalize4 v) = 1 ∧
    ∀ i, v i = norm4 v * normalize4 v i := by
  have hp : 0 < dot v v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change v i ≠ 0 at hi
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i,
      mul_self_pos.mpr hi⟩
  have hn : norm4 v ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨hn,?_,fun i => (mul_div_cancel₀ _ hn).symm⟩
  simp only [dot,normalize4,div_mul_div_comm,← Finset.sum_div]
  change dot v v / (norm4 v * norm4 v) = 1
  rw [← sq,norm4,Real.sq_sqrt hp.le,div_self hp.ne']

/-- Coordinates of the orthogonal projection before normalization. -/
def residual (s v : Col) : Col := fun i => v i - s i * dot s v

theorem projection_formula (s v : Col) (hs : dot s s = 1) (h : ∀ c, (∀ i, v i=s i*c) → False) :
    let w := normalize4 (residual s v)
    let ℓ := norm4 (residual s v)
    dot w w = 1 ∧ dot s w = 0 ∧
      ∀ i, v i = ℓ*w i + dot s v * s i := by
  let u : Col := fun i => v i - s i * dot s v
  have hu : u ≠ 0 := by
    intro hz
    exact h (dot s v) fun i => sub_eq_zero.mp (congrFun hz i)
  obtain ⟨hn,hw,he⟩ := normalize4_spec hu
  refine ⟨hw,?_,fun i => ?_⟩
  · change dot s (normalize4 u) = 0
    simp only [dot, normalize4, ← mul_div_assoc,← Finset.sum_div]
    have e : dot s u = 0 := by
      unfold u
      simp only [dot, mul_sub,← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change dot s v - dot s s * dot s v = 0
      rw [hs,one_mul,sub_self]
    rw [show ∑ i, s i * u i = 0 from e,zero_div]
  · change v i = norm4 u * normalize4 u i + dot s v * s i
    rw [← he]
    unfold u; ring

theorem projection (s v : Col) (hs : dot s s = 1) (h : ∀ c, (∀ i, v i=s i*c) → False) :
    ∃ w : Col, ∃ ℓ : ℝ, dot w w = 1 ∧ dot s w = 0 ∧
      ∀ i, v i = ℓ*w i + dot s v * s i := by
  exact ⟨_,_,projection_formula s v hs h⟩

def cof (s d : Col) : Col :=
  ![s 0 * (d 1 * d 2 * d 3),s 1 * (d 0 * d 2 * d 3),
    s 2 * (d 0 * d 1 * d 3),s 3 * (d 0 * d 1 * d 2)]

def rd (x y : Col) (a b : ℝ) : Col := fun i => -y i*a+x i*b
def ru (x y : Col) (a b : ℝ) : Col := fun i => x i*a+y i*b

theorem root (s x y f : Col) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ dot f (cof s (rd x y a b)) = 0 := by
  let g : ℝ → ℝ := fun t => dot f (cof s (rd x y (Real.cos t) (Real.sin t)))
  have hg : Continuous g := by
    simp [g,dot,Fin.sum_univ_four,cof,rd]
    fun_prop
  have he : g Real.pi = -g 0 := by
    simp [g,dot,Fin.sum_univ_four,cof,rd];ring
  have hm : 0 ∈ g '' Set.Icc 0 Real.pi := by
    rcases le_total (g 0) 0 with h | h
    · apply intermediate_value_Icc Real.pi_pos.le hg.continuousOn
      rw [he]; exact ⟨h,neg_nonneg.mpr h⟩
    · apply intermediate_value_Icc' Real.pi_pos.le hg.continuousOn
      rw [he]; exact ⟨neg_nonpos.mpr h,h⟩
  obtain ⟨t,_,ht⟩ := hm
  exact ⟨_,_,Real.cos_sq_add_sin_sq t,ht⟩

def kp (a ν : Col) : Col :=
  ![0,-4*skew a ν 1 2 3,-4*skew a ν 2 3 1,-4*skew a ν 3 1 2]

def pureMul (r k : Col) := fourQ r (k 1) (k 2) (k 3)
def combo (c d : ℝ) (x y : Col) : Col := fun i => c*x i+d*y i
def minusGram (X Y U V : Col) : Col :=
  fun i => (kp X Y i - kp U V i)/2

/-- The axis in the four coefficient coordinates, including its sign. -/
def projected (s u d : Col) := normalize4 (residual s (weighted s u d))

/-- The common vector Q before normalization in the two real planes. -/
def shared (s u d : Col) : Col :=
  let v := weighted s u d
  let l := norm4 (residual s v)
  let δ := d 0*d 1*d 2*d 3
  fun i => (l^2-δ^2)*(s i*u i)-dot s v*(l*projected s u d i*u i-δ*s i*d i)

theorem normalize_four (v : Col) : normalize4 (fun i => 4*v i) = normalize4 v := by
  have n : dot (fun i => 4*v i) (fun i => 4*v i) = 4^2 * dot v v := by
    simp only [dot,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  funext i
  simp only [normalize4,norm4,n,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (show (0:ℝ) ≤ 4 by norm_num)]
  rw [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]

/-- The two common-plane coefficients and the Gram difference, in bare
Cartan coordinates. All fixed local factors are restored afterwards. -/
theorem coords_formula (s u d R : Col)
    (hs : ∀ i, s i ≠ 0) (hu : dot s s = 1)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (hp : ∃ S C κ, phaseLaw u d S C κ ∧ S^2+C^2=1)
    (hr : R = cof s d) :
    let w := projected s u d
    let q := normalize4 (shared s u d)
    dot w w = 1 ∧ dot s w = 0 ∧ dot q q = 1 ∧
      (let X := colX s w u d; let Y := colY s w u d
       let U := colX s (-w) u d; let V := colY s (-w) u d
       let k := minusGram X Y U V
       (∃ c e, q = combo c e X Y) ∧ (∃ c e, q = combo c e U V) ∧
       k ≠ 0 ∧ ∃ b, ∀ i, pureMul q k i = b * R i) := by
  let w := projected s u d
  let l := norm4 (residual s (weighted s u d))
  obtain ⟨hw,ho,he⟩ := projection_formula s (weighted s u d) hu (not_radial s u d hs hd)
  change dot w w = 1 at hw
  change dot s w = 0 at ho
  let β := dot s (weighted s u d)
  let δ := d 0*d 1*d 2*d 3
  let A : Col := fun i => s i*u i
  let N : Col := fun i => l*w i*u i-δ*s i*d i
  have h1 (i) : R i * u i = weighted s u d i := by
    rw [hr];fin_cases i <;> simp [cof,weighted] <;> ring
  have h2 (i) : R i * d i = δ * s i := by
    rw [hr];fin_cases i <;> simp [cof,δ] <;> ring
  have h3 (i) : R i * u i = l*w i + β*s i := (h1 i).trans (he i)
  have h4 (i) : (l*w i + β*s i)*d i=δ*(s i*u i) := by
    rw [← h3];linear_combination u i * h2 i
  have hA : dot A R = β := by
    unfold β dot;apply Finset.sum_congr rfl;intro i _
    rw [← h1];unfold A;ring
  have hN : dot N R = l^2 - δ^2 := by
    calc
      _ = l^2 * dot w w + l*β*dot s w - δ^2 * dot s s := by
        simp only [dot,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl;intro i _
        unfold N;linear_combination l*w i*h3 i - δ*s i*h2 i
      _ = _ := by rw [hw,ho,hu];ring
  have hP : Plane R A N := by
    obtain ⟨S,C,κ,h,hsc⟩ := hp
    apply plane_of_phase R A N u d S C κ β δ h hsc hd
    intro i
    unfold N A
    linear_combination -R i * h i + S*u i*h3 i + (-S*d i-2*C*u i)*h2 i
  let K := kp A N
  let Q := pureMul R K
  have hQ (i) : Q i = 4 * ((l^2-δ^2)*(s i*u i)-β*(l*w i*u i-δ*s i*d i)) := by
    change fourQ R (-4*skew A N 1 2 3) (-4*skew A N 2 3 1) (-4*skew A N 3 1 2) i = _
    rw [quaternion_plane _ _ _ hP,hN,hA]
  let X := colX s w u d
  let Y := colY s w u d
  let U := colX s (-w) u d
  let V := colY s (-w) u d
  have hX (i) : Q i = 4*l*((l-δ)*X i + (-β)*Y i) := by
    rw [hQ,(right_both_signs _ _ _ _ _ _ _ (h4 i)).1]
    unfold X Y colX colY;ring
  have hU (i) : Q i = 4*l*((l+δ)*U i + β*V i) := by
    rw [hQ,(right_both_signs _ _ _ _ _ _ _ (h4 i)).2]
    simp only [U,V,colX,colY,Pi.neg_apply];ring
  have hl := length_nonzero s u d l hs hd hu
    (column_projected_length _ _ _ _ _ hu hw ho he)
  have hn : Q ≠ 0 := by
    intro h
    obtain ⟨S,C,κ,hh,hsc⟩ := hp
    obtain ⟨h₁,h₂⟩ := full_both s w u d hs hd (cartan_gram_equal s w u d S C κ hh hsc hu hw ho)
    have hl' : 4*l ≠ 0 := mul_ne_zero (by norm_num) hl
    have ha := full_kernel X Y (l-δ) (-β) h₁ fun i =>
      (mul_eq_zero_iff_left hl').mp ((hX i).symm.trans (congrFun h i))
    have hb := full_kernel U V (l+δ) β h₂ fun i =>
      (mul_eq_zero_iff_left hl').mp ((hU i).symm.trans (congrFun h i))
    exact hl (by linarith [ha.1,hb.1])
  let k := minusGram X Y U V
  have hk : ∀ i, l*k i = K i := by
    have E (i j m : Fin 4) :
        l*((-4*skew X Y i j m - -4*skew U V i j m)/2) = -4*skew A N i j m := by
      simp only [skew,X,Y,U,V,A,N,colX,colY, Pi.neg_apply]
      linear_combination
        4*s i*d i*h4 0 - 4*s 0*d 0*h4 i + 4*s m*d m*h4 j - 4*s j*d j*h4 m
    intro i;fin_cases i
    · change l*((0-0)/2) = 0;ring
    · exact E 1 2 3
    · exact E 2 3 1
    · exact E 3 1 2
  obtain ⟨hqn,hqu,_⟩ := normalize4_spec hn
  have eq : normalize4 (shared s u d) = normalize4 Q := by
    rw [← normalize_four (shared s u d)]
    exact congrArg normalize4 (funext hQ).symm
  rw [eq]
  refine ⟨hw,ho,hqu,⟨4*l*(l-δ)/norm4 Q,4*l*(-β)/norm4 Q,?_⟩,
      ⟨4*l*(l+δ)/norm4 Q,4*l*β/norm4 Q,?_⟩,?_,?_⟩
  · funext i;unfold normalize4 combo;rw [hX];ring
  · funext i;unfold normalize4 combo;rw [hU];ring
  · change k ≠ 0
    intro hz;apply hn;unfold Q pureMul
    rw [← hk 1,← hk 2,← hk 3,hz];simp [fourQ]
  · change ∃ b, ∀ i, pureMul (normalize4 Q) k i = b * R i
    refine ⟨-l*(k 1^2+k 2^2+k 3^2)/norm4 Q,?_⟩
    have hq : Q = fourQ R (l*k 1) (l*k 2) (l*k 3) := by rw [hk,hk,hk];rfl
    intro i
    generalize hval : norm4 Q = v
    unfold pureMul normalize4;rw [hval]
    rw [hq]
    fin_cases i <;> simp [fourQ] <;> ring

theorem coords (s u d R : Col)
    (hs : ∀ i, s i ≠ 0) (hu : dot s s = 1)
    (hd : ∀ i j, i ≠ j → d i * u j - u i * d j ≠ 0)
    (hp : ∃ S C κ, phaseLaw u d S C κ ∧ S^2+C^2=1)
    (hr : R = cof s d) :
    ∃ w q : Col, dot w w = 1 ∧ dot s w = 0 ∧ dot q q = 1 ∧
      (let X := colX s w u d; let Y := colY s w u d
       let U := colX s (-w) u d; let V := colY s (-w) u d
       let k := minusGram X Y U V
       (∃ c e, q = combo c e X Y) ∧ (∃ c e, q = combo c e U V) ∧
       k ≠ 0 ∧ ∃ b, ∀ i, pureMul q k i = b * R i) := by
  exact ⟨_,_,coords_formula s u d R hs hu hd hp hr⟩

end SU8.RightAlignment
