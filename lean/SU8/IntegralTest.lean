import SU8.RootFamily

/-! Uniform coefficient height of an integer annihilator for F(z).
Both polynomial degrees are fixed before the inputs are supplied. -/
open SU8.BitCost Polynomial Finset
noncomputable section
namespace SU8.RootFamily
set_option maxHeartbeats 750000

def value (p : ℤ[X]) (z : ℝ) := p.eval₂ (Int.castRingHom ℝ) z
def small (p : ℤ[X]) (v : ℕ) := ∀ i, |p.coeff i| ≤ 2^v

def join (n : ℕ) (p f : ℤ[X]) (i : ℕ) : ℤ :=
  if i ≤ n then p.coeff i else f.coeff (i-(n+1))

variable {p f : ℤ[X]} {n k v : ℕ} {z : ℝ}

theorem join_bound (hp : small p v) (hf : small f v) (n i : ℕ) :
    |join n p f i| ≤ 2^v := by
  rw [join]
  split
  · exact hp _
  · exact hf _

theorem make (hn : p.natDegree = n) (hp : p ≠ 0) (hz : value p z = 0) (f : ℤ[X]) :
    (join n p f n : ℝ) ≠ 0 ∧
    ∑ i ∈ range (n+1), (join n p f i : ℝ) * z ^ i = 0 := by
  constructor
  · rw [join,if_pos le_rfl,← hn]
    exact_mod_cast (mt leadingCoeff_eq_zero.mp hp : p.leadingCoeff ≠ 0)
  · rw [value,eval₂_eq_sum_range,hn] at hz
    refine Eq.trans (sum_congr rfl ?_) hz
    intro i hi
    rw [join,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]
    rfl

theorem family (n k : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ (p f : ℤ[X]) (v : ℕ) (z : ℝ),
    p.natDegree = n → p ≠ 0 → value p z = 0 → f.natDegree < k →
    1 ≤ v → small p v → small f v →
    ∃ l : List ℤ, l.length ≤ C ∧ presents (C*v) l (value f z) := by
  obtain ⟨fs,h⟩ := uniform n k
  refine ⟨weight fs,by unfold weight;omega,?_⟩
  intro p f v z hn hp hz hk hv h₁ h₂
  obtain ⟨ha,hb⟩ := make hn hp hz f
  let a : Point n := ⟨join n p f,z,ha,hb⟩
  refine ⟨fs.map (run a.x),?_,?_⟩
  · exact (book_bound hv (join_bound h₁ h₂ n) (tariff:=id) monotone_id fs).1
  · have t := h a v hv (join_bound h₁ h₂ n)
    have e : value f z = ∑ i ∈ range k, (a.x (n+1+i) : ℝ) * a.z ^ i := by
      rw [value,eval₂_eq_sum_range' _ hk]
      apply sum_congr rfl
      intro i _
      change _ = (join n p f (n+1+i) : ℝ)*z^i
      rw [join,if_neg (by omega),Nat.add_sub_cancel_left]
      rfl
    rw [e]
    exact t

theorem enlarge {l : List ℤ} (h : presents n l z) (u : n ≤ k) : presents k l z :=
  ⟨fun i hi => (h.1 i hi).trans (pow_le_pow_right₀ (by norm_num) u),h.2⟩

theorem simultaneous (n k : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ (p f : ℤ[X]) (v : ℕ) (z : ℝ),
    p.natDegree = n → p ≠ 0 → value p z = 0 → f.natDegree < k →
    1 ≤ v → small p v → small f v →
    |z| ≤ 2^(C*v)+1 ∧ ∃ l : List ℤ, presents (C*v) l (value f z) := by
  obtain ⟨c,hc,h⟩ := family n k
  obtain ⟨d,_,g⟩ := family n 2
  refine ⟨c+d,by omega,?_⟩
  intro p f v z hn hp hz hk hv h₁ h₂
  have hx : small X v := by
    intro i
    rw [coeff_X]
    split
    · rw [abs_one];exact one_le_pow₀ (by norm_num)
    · rw [abs_zero];positivity
  obtain ⟨l,_,hl⟩ := g p X v z hn hp hz (by simp) hv h₁ hx
  obtain ⟨m,_,hm⟩ := h p f v z hn hp hz hk hv h₁ h₂
  rw [value,eval₂_X] at hl
  exact ⟨root_size (enlarge hl (Nat.mul_le_mul_right v (by omega))),
    m,enlarge hm (Nat.mul_le_mul_right v (by omega))⟩

end SU8.RootFamily
