import SU8.Packing
import SU8.CodeAccuracy

/-! A uniform lower bound for arbitrary decoders, even with nonunitary
centers. A grid in 63 independent real coordinates gives the leading
coefficient without any assumption on the differentiability of a decoder. -/
open Matrix SU8.Budget SU8.Encoding
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Packing
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Coord := {v : Fin 8 × Fin 8 // v ≠ (Fin.last 7,Fin.last 7)}
abbrev Grid (k : ℕ) := Coord → Fin (2^k)
variable {k : ℕ}

theorem coordinates : Fintype.card Coord = 63 := by decide +kernel

theorem count (k : ℕ) : Fintype.card (Grid k) = 2^(63*k) := by
  rw [Fintype.card_fun,Fintype.card_fin,coordinates,← pow_mul,mul_comm]

def cell (a : Grid k) (i j : Fin 8) : ℝ :=
  if h : (i,j) ≠ (Fin.last 7,Fin.last 7) then
    (a ⟨(i,j),h⟩).val * (1024 * eta (k+30)) else 0

def raw (a : Grid k) : Mat := Matrix.of fun i j => ⟨cell a i j, -cell a i j⟩

theorem cell_bound (a : Grid k) (i j : Fin 8) :
    |cell a i j| ≤ 1/1048576 := by
  unfold cell;split
  · rename_i e
    have h : ((a ⟨(i,j),e⟩).val:ℝ) ≤ 2^k := by exact_mod_cast (a ⟨(i,j),e⟩).isLt.le
    have p := eta_pos (k+30)
    rw [abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1024*eta (k+30))).trans
    rw [eta,pow_add,← mul_div_assoc,← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    apply le_of_eq;ring
  · norm_num

theorem raw_small (a : Grid k) : ‖Proxy.H (raw a)‖ ≤ 1/1024 := by
  have h (i j : Fin 8) : ‖raw a i j‖ ≤ 2/1048576 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |cell a i j| + |-cell a i j| ≤ _
    rw [abs_neg];linarith [cell_bound a i j]
  have e : ‖raw a‖ ≤ 64*(2/1048576) := Proxy.op_of_entries (n:=7) (raw a) rfl h
  apply (norm_sub_le _ _).trans
  rw [l2_opNorm_conjTranspose]
  linarith

theorem raw_corner (a : Grid k) : Proxy.H (raw a) (Fin.last 7) (Fin.last 7) = 0 := by
  apply Complex.ext <;> simp [Proxy.H,raw,cell,Complex.star_def]

theorem read_cell (a b : Grid k) (i j : Fin 8) :
    |cell a i j - cell b i j| ≤ ‖Proxy.H (raw a) - Proxy.H (raw b)‖ := by
  let X := Proxy.H (raw a) - Proxy.H (raw b)
  apply le_trans _ (Proxy.op_entry (n:=7) X i j)
  have key : (X i j).im - (X i j).re = 2*(cell a i j - cell b i j) := by
    simp [X,Proxy.H,raw,Complex.star_def];ring
  have h := abs_le.mp (Complex.abs_re_le_norm (X i j))
  have g := abs_le.mp (Complex.abs_im_le_norm (X i j))
  rw [abs_le]; constructor <;> linarith

theorem separated (a b : Grid k)
    (h : ‖embed (raw a) - embed (raw b)‖ ≤ 4*eta (k+30)) : a = b := by
  have z := recovery _ _ (raw_small a) (raw_small b) (raw_corner a) (raw_corner b)
  have hz := z.trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 128))
  funext g
  rcases g with ⟨⟨i,j⟩,e⟩
  have q := (read_cell a b i j).trans hz
  rw [cell,cell,dif_pos e,dif_pos e,← sub_mul,abs_mul,abs_of_pos
    (show 0 < 1024*eta (k+30) by have := eta_pos (k+30); positivity)] at q
  have t : |((a ⟨(i,j),e⟩).val:ℝ) - (b ⟨(i,j),e⟩).val| < 1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1024 * eta (k+30) by
      have := eta_pos (k+30)
      positivity)
    exact q.trans_lt (by linarith [eta_pos (k+30)])
  have a1 : ((a ⟨(i,j),e⟩).val:ℝ) < (b ⟨(i,j),e⟩).val+1 := by linarith [abs_lt.mp t]
  have b1 : ((b ⟨(i,j),e⟩).val:ℝ) < (a ⟨(i,j),e⟩).val+1 := by linarith [abs_lt.mp t]
  have aa : (a ⟨(i,j),e⟩).val < (b ⟨(i,j),e⟩).val+1 := by exact_mod_cast a1
  have bb : (b ⟨(i,j),e⟩).val < (a ⟨(i,j),e⟩).val+1 := by exact_mod_cast b1
  apply Fin.ext; omega

theorem packing {α : Type} [Fintype α] (D : α → Mat) (k : ℕ)
    (cover : ∀ U : Mat, Uᴴ*U = 1 → U.det = 1 → ∃ w, ‖D w - U‖ ≤ 2*eta (k+30)) :
    2^(63*k) ≤ Fintype.card α := by
  have pick (a : Grid k) := cover (embed (raw a)) (special (raw a)).1 (special (raw a)).2
  choose w hw using pick
  have inj : Function.Injective w := by
    intro a b e
    apply separated
    have ha := hw a
    rw [e,norm_sub_rev] at ha
    have hh := add_le_add ha (hw b)
    have hl := (norm_add_le _ _).trans hh
    rw [sub_add_sub_cancel] at hl
    exact hl.trans_eq (by ring)
  rw [← count]
  exact Fintype.card_le_of_injective w inj

/-- There are strictly fewer than 2^(L+1) binary words of length at
most L. The estimate is independent of the choice of decoder. -/
theorem information_lower {α : Type} [Fintype α] (D : α → Mat) (L : ℕ)
    (capacity : Fintype.card α < 2^(L+1))
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (cover : ∀ U : Mat, Uᴴ*U = 1 → U.det = 1 → ∃ w, ‖D w - U‖ ≤ ε) :
    63*precision ε ≤ L + 1890 := by
  by_cases h : 30 ≤ precision ε
  · have c := (precision_bounds h0 h1).2.2
    obtain ⟨k,hk⟩ : ∃ k, precision ε = k+30 := ⟨precision ε-30,by omega⟩
    rw [hk] at c
    have d := packing D k (by
      intro U hu hd
      obtain ⟨w,hw⟩ := cover U hu hd
      exact ⟨w,hw.trans c⟩)
    have p : 63*k < L+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (d.trans_lt capacity)
    omega
  · omega

end SU8.Packing
