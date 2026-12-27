import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-field certificate for the supplied coefficient lists, Appendices A and D

Each large computation is checked by exact natural-number reduction in the kernel.
We use a proved carry-free Kronecker substitution, rather than treating the
generator's modular polynomial computations as premises.
-/
namespace SU8.Residue
open Polynomial
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem prime : Nat.Prime 1009 := by decide +kernel
local instance : Fact (Nat.Prime 1009) := ⟨prime⟩
abbrev K := ZMod 1009
theorem field_constants : (469 : K)^2 = -1 ∧ (192 : K)^4 = -1 ∧ (192 : K)*247 = 1 ∧
    (418:K)*0 - 199*820 = 278 ∧ (349:K)^70*247 = 649 := by decide +kernel

theorem unpack_step (p : ℕ[X]) (x : ℕ) :
    p.eval x = p.coeff 0 + x*p.divX.eval x := by
  conv_lhs => rw [← X_mul_divX_add p]
  simp [add_comm]

theorem unpack_unique (b : ℕ) (hb : 0 < b) (p q : ℕ[X]) (ep : p.eval 1 < b)
    (eq : q.eval 1 < b) (h : p.eval b = q.eval b) : p = q := by
  ext n
  induction n generalizing p q with
  | zero =>
    rw [unpack_step p,unpack_step q] at h
    rw [unpack_step p] at ep
    rw [unpack_step q] at eq
    have hp : p.coeff 0 < b := by omega
    have hq : q.coeff 0 < b := by omega
    have hh := congrArg (fun x => x % b) h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] using hh
  | succ n ih =>
    rw [unpack_step p,unpack_step q] at h
    rw [unpack_step p,one_mul] at ep
    rw [unpack_step q,one_mul] at eq
    have hp : p.coeff 0 < b := by omega
    have hq : q.coeff 0 < b := by omega
    have hh := congrArg (fun x => x % b) h
    have h0 : p.coeff 0 = q.coeff 0 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] using hh
    rw [h0] at h
    rw [← coeff_divX, ← coeff_divX]
    exact ih _ _ (by omega) (by omega) (Nat.mul_left_cancel hb (Nat.add_left_cancel h))

noncomputable def series : List ℕ → ℕ[X]
  | [] => 0
  | a::s => C a + X * series s

def run (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::s => a + x * run x s

def drun (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | _::s => run x s + x * drun x s

theorem run_eval (x : ℕ) (s : List ℕ) : (series s).eval x = run x s := by
  induction s <;> simp_all [run,series]

theorem drun_eval (x : ℕ) (s : List ℕ) : (derivative (series s)).eval x = drun x s := by
  induction s <;> simp_all [drun,series,derivative_mul,run_eval]

def modulus : ℕ := 2^256

structure Code where
  obj : ℕ[X]
  size : ℕ
  packed : ℕ
  size_ok : obj.eval 1 = size
  packed_ok : obj.eval modulus = packed

namespace Code
noncomputable def L (s : List ℕ) : Code :=
  ⟨series s,run 1 s,run modulus s,run_eval _ _,run_eval _ _⟩
noncomputable def D (s : List ℕ) : Code :=
  ⟨derivative (series s),drun 1 s,drun modulus s,drun_eval _ _,drun_eval _ _⟩
noncomputable def A (p q : Code) : Code :=
  ⟨p.obj + q.obj, p.size+q.size,p.packed+q.packed,
    by rw [eval_add,p.size_ok,q.size_ok], by rw [eval_add,p.packed_ok,q.packed_ok]⟩
noncomputable def M (p q : Code) : Code :=
  ⟨p.obj * q.obj, p.size*q.size,p.packed*q.packed,
    by rw [eval_mul,p.size_ok,q.size_ok], by rw [eval_mul,p.packed_ok,q.packed_ok]⟩
noncomputable def P (p : Code) (d : ℕ) : Code :=
  ⟨p.obj ^ d, p.size^d,p.packed^d,
    by rw [eval_pow,p.size_ok], by rw [eval_pow,p.packed_ok]⟩
noncomputable def value (p : Code) : K[X] := p.obj.map (Nat.castRingHom K)
def ok (p q : Code) : Bool :=
  p.size < modulus && q.size < modulus && p.packed == q.packed
end Code
section CodeTheorems
open Code
theorem Code.check (p q : Code) (h : ok p q = true) : p.obj = q.obj := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  apply unpack_unique modulus (by decide +kernel)
  · rw [p.size_ok]; exact h.1.1
  · rw [q.size_ok]; exact h.1.2
  · rw [p.packed_ok,q.packed_ok]; exact h.2

noncomputable def Code.extra (p : Code) (a : List ℕ) : Code := A p (M (L [1009]) (L a))
theorem Code.extra_value (p : Code) (a : List ℕ) : (extra p a).value = p.value := by
  have hz : (L [1009]).value = 0 := by
    change (series [1009]).map (Nat.castRingHom K) = 0
    rw [series,series,mul_zero,add_zero,Polynomial.map_C]
    change C ((1009 : ℕ) : ZMod 1009) = 0
    rw [ZMod.natCast_self,Polynomial.C_0]
  change (p.obj + (L [1009]).obj * (L a).obj).map (Nat.castRingHom K) = _
  rw [Polynomial.map_add, Polynomial.map_mul]
  change p.value + (L [1009]).value * (L a).value = _
  rw [hz,zero_mul,add_zero]
theorem Code.equal_mod (p q : Code) (a b : List ℕ)
    (h : ok (extra p a) (extra q b) = true) : p.value = q.value := by
  have eq : (extra p a).value = (extra q b).value := congrArg (Polynomial.map (Nat.castRingHom K)) (check _ _ h)
  rwa [extra_value,extra_value] at eq
theorem Code.coprime (p q : Code) (u v a b : List ℕ)
    (h : ok (extra (A (M (L u) p) (M (L v) q)) a) (extra (L [1]) b) = true) :
    IsCoprime p.value q.value := by
  refine ⟨(L u).value, (L v).value, ?_⟩
  have he := equal_mod _ _ _ _ h
  simpa [value,A,M,L,series] using he

theorem Code.eval_mul (a b : Code) : (M a b).value = a.value * b.value :=
  Polynomial.map_mul _

theorem Code.eval_pow (a : Code) (i : ℕ) : (P a i).value = a.value ^ i :=
  Polynomial.map_pow _ _

theorem Code.eval_der (a : List ℕ) : (D a).value = derivative (L a).value :=
  (Polynomial.derivative_map _ _).symm

theorem Code.series_coeff (l : List ℕ) (n : ℕ) :
    (series l).coeff n = l[n]?.getD 0 := by
  induction l generalizing n with
  | nil => simp [series]
  | cons a t ih =>
    cases n with
    | zero => simp [series]
    | succ n => simp [series,coeff_X_mul,ih,coeff_C]

theorem Code.metadata (l : List ℕ) (d e : ℕ) (hl : l.length = d+1)
    (he : l[d]?.getD 0 = e) (hne : (e : K) ≠ 0) :
    (L l).value.natDegree = d ∧ (L l).value.leadingCoeff = (e : K) := by
  have hc (n : ℕ) : (L l).value.coeff n = (l[n]?.getD 0 : ℕ) := by
    simp [L,value,coeff_map,series_coeff]
  have hd : (L l).value.natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      rw [hc,List.getElem?_eq_none (by omega : l.length ≤ n)]
      simp
    · rwa [hc,he]
  exact ⟨hd,by rw [leadingCoeff,hd,hc,he]⟩

end CodeTheorems

theorem fermat_value :
    (Code.A (Code.P (Code.L [0,1]) 1009) (Code.L [0,1008])).value =
    X^1009 - (X : K[X]) := by
  have hh : (1008:K) = -1 := by decide +kernel
  simp [Code.A,Code.P,Code.L,Code.value,series,hh,sub_eq_add_neg]
  have hx : (1008:K[X]) = -1 := by simpa using congrArg (C : K →+* K[X]) hh
  rw [hx,mul_neg_one]

theorem no_zeros {p : K[X]} (h : IsCoprime p (X^1009-X)) (z : K) : p.eval z ≠ 0 := by
  intro he
  obtain ⟨u,v,hb⟩ := h
  have hh := congrArg (Polynomial.eval z) hb
  simp only [eval_add, eval_mul, eval_sub, eval_pow,eval_X,eval_one,ZMod.pow_card,he] at hh
  simp at hh

theorem avoid {F : Type*} [Field F] [Algebra K F] {x : F}
    {p q : K[X]} (h : IsCoprime p q) (hp : aeval x p = 0) : aeval x q ≠ 0 := by
  intro hq
  obtain ⟨u,v,hb⟩ := h
  have hh := congrArg (aeval x) hb
  simp [hp,hq] at hh

theorem regroup {R : Type*} [CommRing R] (a b c d e f : R)
    (h : a^6 * b^2 * c = d) (h' : c * e = a^2 * f) : d * e = a^8 * b^2 * f := by
  rw [← h, mul_assoc, h']
  ring


/- Ascending Sylvester convention in Appendix A. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) K
def rowCoeff (f : List ℕ) (s j : ℕ) : K :=
  if s ≤ j then (f[j-s]?.getD 0 : ℕ) else 0

def ascSylvester (d e : ℕ) (f g : List ℕ) : Mat (d+e) :=
  Matrix.of fun i j => if i.val < e then rowCoeff f i.val j.val
                       else rowCoeff g (i.val - e) j.val

def fromRows (n : ℕ) (t : List (List ℕ)) : Mat n :=
  Matrix.of fun i j => ((t[i.val]?.getD [])[j.val]?.getD 0 : ℕ)

def lu_spec {n : ℕ} (A L U : Mat n) (r : K) : Prop :=
  (∀ i j : Fin n, i < j → L i j = 0) ∧
  (∀ i j : Fin n, j < i → U i j = 0) ∧
  (∀ i j : Fin n, A i j = (List.ofFn fun k => L i k * U k j).sum) ∧
  (List.ofFn fun i => L i i).prod * (List.ofFn fun i => U i i).prod = r

instance {n : ℕ} (A L U : Mat n) (r : K) : Decidable (lu_spec A L U r) := by
  unfold lu_spec
  infer_instance

theorem det_lu {n : ℕ} (A L U : Mat n) (r : K) (h : lu_spec A L U r) :
    A.det = r := by
  obtain ⟨hl, hu, ha, hr⟩ := h
  have ht : L.BlockTriangular OrderDual.toDual := fun i j hij => hl i j hij
  have ht' : U.BlockTriangular id := fun i j hij => hu i j hij
  have hA : A = L * U := by
    ext i j
    rw [ha, Matrix.mul_apply, List.sum_ofFn]
  rw [hA, Matrix.det_mul, Matrix.det_of_lowerTriangular L ht, Matrix.det_of_upperTriangular ht']
  simpa only [List.prod_ofFn] using hr


/-- Lift a root obstruction through reduction of an integral polynomial.
The leading coefficient must survive; this is the denominator condition. -/
theorem rational_obstruction (f : ℤ →+* K) (p : ℤ[X]) (hlead : f p.leadingCoeff ≠ 0)
    (hbase : ∀ z : K, (p.map f).eval z ≠ 0) (x : ℚ) : aeval x p ≠ 0 := by
  intro hx
  let a := IsFractionRing.num ℤ x
  let b : ℤ := IsFractionRing.den ℤ x
  have hb : f b ≠ 0 := by
    intro he
    apply hlead
    obtain ⟨c,hc⟩ := den_dvd_of_is_root hx
    change p.leadingCoeff = b * c at hc
    rw [hc,map_mul,he,zero_mul]
  have hr : (p.scaleRoots b).eval a = 0 := num_isRoot_scaleRoots_of_aeval_eq_zero hx
  let y := f a / f b
  have he : f b * y = f a := mul_div_cancel₀ _ hb
  have h := scaleRoots_eval₂_mul (p:=p) f y b
  rw [he,eval₂_at_apply,hr,map_zero,← eval_map] at h
  exact mul_ne_zero (pow_ne_zero p.natDegree hb) (hbase y) h.symm


def lu_row {n : ℕ} (A L U : Mat n) (i : Fin n) : Bool :=
  (List.finRange n).all fun j =>
    decide (i < j → L i j = 0) &&
    decide (j < i → U i j = 0) &&
    decide (A i j = (List.ofFn fun k => L i k * U k j).sum)

theorem check_lu {n : ℕ} (A L U : Mat n) (r : K) (h : ∀ i, lu_row A L U i = true)
    (hdet : (List.ofFn fun i => L i i).prod * (List.ofFn fun i => U i i).prod = r) :
    A.det = r := by
  simp only [lu_row, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at h
  apply det_lu A L U r
  exact ⟨fun i j => (h i j).1.1, fun i j => (h i j).1.2,
        fun i j => (h i j).2,hdet⟩


open Polynomial IsLocalization IsFractionRing
open scoped nonZeroDivisors

theorem primitive_dvd {p : ℤ[X]} {d : ℚ[X]} (h : d ∣ p.map (algebraMap ℤ ℚ)) :
    (integerNormalization ℤ⁰ d).primPart ∣ p := by
  by_cases hp : p = 0
  · rw [hp]; exact dvd_zero _
  have hu (s : ℤ) (hs : s ≠ 0) : IsUnit (C (algebraMap ℤ ℚ s)) := by
    rw [isUnit_C,isUnit_iff_ne_zero]
    exact fun h0 => hs (IsFractionRing.injective ℤ ℚ (h0.trans (map_zero _).symm))
  have hd : (integerNormalization ℤ⁰ d).primPart.map (algebraMap ℤ ℚ) ∣ d := by
    obtain ⟨⟨s,hs⟩, he⟩ := integerNormalization_map_to_map ℤ⁰ d
    rw [Subtype.coe_mk, Algebra.smul_def, Polynomial.algebraMap_apply] at he
    apply (hu s (mem_nonZeroDivisors_iff_ne_zero.mp hs)).dvd_mul_left.mp
    rw [← he]
    exact Polynomial.map_dvd _ (primPart_dvd _)
  have hd' := hd.trans h
  rw [p.eq_C_content_mul_primPart, Polynomial.map_mul,Polynomial.map_C] at hd'
  have hpc : p.content ≠ 0 := mt content_eq_zero_iff.mp hp
  apply ((isPrimitive_primPart _).dvd_primPart_iff_dvd hp).mp
  exact (isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map
      (isPrimitive_primPart p) ((hu p.content hpc).dvd_mul_left.mp hd')

/-- Coprimality lifts to characteristic zero even if the degree of
the second polynomial drops upon reduction. -/
theorem lift_coprime (p q : ℤ[X]) (f : ℤ →+* K) (hp : f p.leadingCoeff ≠ 0)
    (h : IsCoprime (p.map f) (q.map f)) :
    IsCoprime (p.map (algebraMap ℤ ℚ)) (q.map (algebraMap ℤ ℚ)) := by
  apply IsRelPrime.isCoprime
  intro d h1 h2
  let r := (integerNormalization ℤ⁰ d).primPart
  have hd : d ≠ 0 := by
    intro he
    rw [he, zero_dvd_iff] at h1
    have hz : p = 0 := Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
      (h1.trans (Polynomial.map_zero _).symm)
    simp [hz] at hp
  have hpr : r ∣ p := primitive_dvd h1
  have hqr : r ∣ q := primitive_dvd h2
  have hur : IsUnit (r.map f) := h.isRelPrime (Polynomial.map_dvd _ hpr) (Polynomial.map_dvd _ hqr)
  have hl : f r.leadingCoeff ≠ 0 := by
    obtain ⟨a, ea⟩ := hpr
    rw [ea,leadingCoeff_mul,map_mul] at hp
    exact left_ne_zero_of_mul hp
  have hr := natDegree_eq_zero_of_isUnit hur
  rw [natDegree_map_of_leadingCoeff_ne_zero f hl] at hr
  apply isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=ℤ) hd
  apply (IsPrimitive.isUnit_iff_isUnit_map (K:=ℚ) (isPrimitive_primPart _)).mpr
  have hn : r.map (algebraMap ℤ ℚ) ≠ 0 := by
    intro he
    apply (isPrimitive_primPart (integerNormalization ℤ⁰ d)).ne_zero
    exact Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
        (he.trans (Polynomial.map_zero _).symm)
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree hn]
  rw [Nat.eq_zero_of_le_zero (natDegree_map_le.trans hr.le)]
  rfl


theorem lift_scaled (p q : ℤ[X]) (f : ℤ →+* K) (hp : f p.leadingCoeff ≠ 0)
    (P Q : K[X]) (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (ep : p.map f = C u * P) (eq : q.map f = C v * Q)
    (h : IsCoprime P Q) :
    IsCoprime (p.map (algebraMap ℤ ℚ)) (q.map (algebraMap ℤ ℚ)) := by
  apply lift_coprime _ _ f hp
  rw [ep,eq]
  exact (isCoprime_mul_units_left (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hu))
      (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hv)) _ _).mpr h

theorem lift_bad_locus (p q : ℤ[X]) (f : ℤ →+* K) (hp : f p.leadingCoeff ≠ 0)
    (P Q : K[X]) (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (ep : p.map f = C u * P) (eq : q.map f = C v * Q)
    (h : IsCoprime P (derivative P * Q)) :
    IsCoprime (p.map (algebraMap ℤ ℚ))
      (derivative (p.map (algebraMap ℤ ℚ)) * q.map (algebraMap ℤ ℚ)) := by
  rw [derivative_map, ← Polynomial.map_mul]
  apply lift_scaled _ _ _ hp _ _ _ _ hu (mul_ne_zero hu hv) ep _ h
  rw [Polynomial.map_mul, ← derivative_map,ep,eq,derivative_mul,
    derivative_C,zero_mul,zero_add,map_mul]
  ring

theorem rational_simple_avoid {F : Type*} [Field F] [Algebra ℚ F] {x : F}
    {p q : ℚ[X]} (h : IsCoprime p (derivative p * q)) (hp : aeval x p = 0) :
    aeval x (derivative p) ≠ 0 ∧ aeval x q ≠ 0 := by
  have hn : aeval x (derivative p * q) ≠ 0 := by
    intro he
    obtain ⟨u,v,hb⟩ := h
    have hh := congrArg (aeval x) hb
    simp only [map_add, map_one, map_mul, hp, zero_add, mul_zero] at hh
    rw [map_mul] at he
    rw [he,mul_zero] at hh
    exact zero_ne_one hh
  rw [map_mul] at hn
  exact ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩
end SU8.Residue

