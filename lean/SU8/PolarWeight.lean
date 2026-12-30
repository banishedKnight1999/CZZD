import SU8.PolarPolynomial

/-! Weight accounting through the two radicals and the exterior
square. All statements hold before evaluating the proxy symbols. -/
open Matrix SU8.Radical SU8.Weight
noncomputable section
namespace SU8.PolarPolynomial
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {R : Type} [CommRing R] (f : Rule R)

theorem half_bound : f.has 0 (half R) := by simpa [half] using f.nat 505
theorem scale_bound : f.has 0 (scale R) := by simpa [scale] using f.nat 1010

def Low (o : Blocks R) :=
  f.mat (1,0) o.a ∧ f.mat (1,0) o.b ∧ f.mat (1,0) o.c ∧ f.mat (1,0) o.d

def Line (o : Split R) :=
  f.mat (1,1) o.h₀ ∧ f.mat (1,0) o.h₁ ∧ f.mat (1,1) o.k₀ ∧ f.mat (1,0) o.k₁

def Constant (U : Family R) := ∀ i, f.mat 0 (U i)

structure Bounds (t : Terms R) : Prop where
  b : f.has (3,3) t.b
  q : f.has (4,4) t.q
  d : f.has (4,4) t.d
  p₀ : f.has (36,33) t.p₀
  p₁ : f.has (34,31) t.p₁

theorem split_bound {o : Blocks R} {z : R} (h : Low f o) (hz : f.has (0,1) z) :
    Line f (split z o) := by
  obtain ⟨a,b,c,d⟩ := h
  have l := half_bound f
  have t (A : M 4 R) (ha : f.mat (1,0) A) :
      f.mat (1,1) (scale R • A) :=
    fun i j => f.mono (by decide : ((1,0):B) ≤ (1,1)) (f.times (scale_bound f) (ha i j))
  exact ⟨f.mat_add (t _ (f.mat_add b c)) (f.mat_smul (f.times l hz) (f.mat_sub d a)),
    f.mat_smul l (f.mat_add d a),
    f.mat_sub (t _ (f.mat_sub d a)) (f.mat_smul (f.times l hz) (f.mat_add b c)),
    f.mat_smul l (f.mat_sub c b)⟩

theorem square_bound {z : R} (hz : f.has (0,1) z) : f.has (0,2) (square z) := by
  rw [square,sq]
  refine f.add (f.mul hz hz) (f.mono (by decide : (0:B) ≤ (0,2)) ?_)
  simpa using f.nat 4

variable {U V : Family R} {A B₁ : M 4 R}

theorem wedge_bound {a b : B} (u : Constant f U) (v : Constant f V)
    (h : f.mat a A) (k : f.mat b B₁) :
    f.mat (a+b) (wedge U V A B₁) := by
  intro i j
  have t : f.has 0 (half R ^ 2) := by rw [sq];exact f.times (half_bound f) (half_bound f)
  apply f.times t
  simpa only [zero_add,add_zero] using f.tr (f.mat_mul
    (f.mat_mul (f.mat_mul (f.mat_transpose (v j)) (f.mat_transpose h)) (u i)) k)

theorem reduced_bound {W : R} (hw : f.has (0,2) W)
    (u : Constant f U) (v : Constant f V) (a : f.mat (3,3) A) (b : f.mat (3,2) B₁) :
    f.has (36,33) (reduced W U V A B₁) := by
  have x₂ := f.mat_smul hw (wedge_bound f u v b b)
  have x := f.mat_add (wedge_bound f u v a a) x₂
  have y₂ := wedge_bound f u v b a
  have y := f.mat_add (wedge_bound f u v a b) y₂
  have da := f.mat_mul x y
  have d := f.mat_sub (f.mat_mul y x) da
  exact f.mat_det (f.mat_add d (f.mat_transpose d))

theorem marker_bound {W q : R} {L J : M 4 R} (hw : f.has (0,2) W)
    (hq : f.has (4,4) q) (u : Constant f U) (v : Constant f V)
    (a : f.mat (1,1) A) (b : f.mat (1,0) B₁)
    (l : f.mat (3,3) L) (j : f.mat (3,2) J) :
    f.has (36,33) (marker W q U V A B₁ L J).a ∧
    f.has (34,31) (marker W q U V A B₁ L J).b := by
  let g := f.extend q (2,2) hq
  have emb {m : B} {x : R} (h : f.has m x) : g.has m (base q x) := f.embed _ _ _ h
  have mat {m : B} {a : M 4 R} (h : f.mat m a) : g.mat m ((base q).mapMatrix a) :=
    fun i j => emb (h i j)
  have r : g.has (2,2) (root q) := f.generator _ _ _
  exact reduced_bound g (emb hw) (U:=family (base q) U) (V:=family (base q) V)
    (fun i => mat (u i)) (fun i => mat (v i))
    (g.mat_add (mat l) (g.mat_smul r (mat a)))
    (g.mat_add (mat j) (g.mat_smul r (mat b)))

theorem terms_bound {o : Split R} {W : R} (hw : f.has (0,2) W)
    (u : Constant f U) (v : Constant f V) (h : Line f o) :
    Bounds f (terms W U V o) := by
  obtain ⟨i,j,a,b⟩ := h
  have k := half_bound f
  have m := scale_bound f
  have k3 : f.has 0 (half R ^ 3) := by rw [pow_succ,sq]; exact f.times (f.times k k) k
  have m2 : f.has 0 (scale R ^ 2) := by rw [sq];exact f.times m m
  have k2 : f.has 0 ((half R * scale R) ^ 2) := by
    rw [sq]; exact f.times (f.times k m) (f.times k m)
  have t : f.has 0 (3:R) := by simpa using f.nat 3
  have t4 : f.has 0 (4:R) := by simpa using f.nat 4
  have d : f.mat (2,2) (gram₀ W o.k₀ o.k₁) :=
    f.mat_sub (f.mat_mul a a) (f.mat_smul hw (f.mat_mul b b))
  have e : f.mat (2,1) (gram₁ o.k₀ o.k₁) :=
    f.mat_sub (f.mat_mul a b) (f.mat_mul b a)
  have s := f.times (f.times k m) (f.tr d)
  have q := f.sub (f.times (f.times k3 m) (f.pow 2 (f.tr d)))
    (f.times k2 (f.add (f.tr (f.mat_mul d d)) (f.mul hw (f.tr (f.mat_mul e e)))))
  have la := f.mat_smul hw (f.mat_mul b e)
  have lb := f.mat_smul m2 (f.mat_add (f.mat_mul a d) la)
  have lc := f.mat_mul b d
  have ld := f.mat_smul m2 (f.mat_add (f.mat_mul a e) lc)
  have l := f.mat_sub (f.mat_smul s a) lb
  have n := f.mat_sub (f.mat_smul s b) ld
  have p := marker_bound f hw q u v a b l n
  exact ⟨f.add (f.tr (f.mat_mul i (f.mat_mul i i)))
    (f.mul (f.times t hw) (f.tr (f.mat_mul i (f.mat_mul j j)))),q,
    f.sub (f.pow 2 s) (f.times t4 q),p.1,p.2⟩

end SU8.PolarPolynomial
