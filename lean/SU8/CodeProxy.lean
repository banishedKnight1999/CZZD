import SU8.CodeAccuracy
import SU8.ProxySelection

/-! Appendix C. The proxy route to a certificate. Every exact
factorization of the selected proxy, regardless of the selected frame
and root, has the same final error budget. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Budget SU8.Fiber
open SU8.FixedProxy SU8.ProxySelection
open scoped Matrix.L2OpNorm
noncomputable section
namespace SU8.Encoding
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

variable {p : ℕ} {R U V : Mat8}

theorem round_factorization {z : QIS63} {a : Packets p}
    (hz : (decode z).submatrix index.symm index.symm = V)
    (h : Matches p (table a) z) :
    ∃ q : Bool, F (output (p:=p) (q,a) - V) ≤ 189 / denom p := by
  obtain ⟨_,_,s,hs,e⟩ := table_error h
  have hbit : ∃ q : Bool, signedTable (p:=p) (q,a) = s • decode (table a) := by
    rcases hs with rfl|rfl
    · exact ⟨false,by simp [signedTable]⟩
    · exact ⟨true,by simp [signedTable]⟩
  obtain ⟨q,hq⟩ := hbit
  refine ⟨q,?_⟩
  rw [output,← hz,norm_index,hq]
  have hr : root T ≤ 3 := by
    rw [root,dim];norm_num;exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hn := denom_pos p
  apply e.trans
  exact (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (63:ℕ)/denom p)).trans_eq (by norm_num;ring)

theorem proxy_accepts (hp : 1 ≤ p) (hin : ‖R-U‖ ≤ 1/2^(p+37))
    (hv : F (V-U) < eta p / 4096) {w : Code p}
    (hw : F (output w-V) ≤ 189 / denom p) : Accept p R w := by
  apply (verifier p R U (output w) hin).2.trans
  have h : 189/denom p ≤ 3/4 * eta p := by
    rw [div_le_iff₀ (denom_pos p)]
    linarith only [denom_eta p hp,eta_pos p]
  have hi := (F_tri (output w) V U).trans (add_le_add (hw.trans h) hv.le)
  rw [show 1170 / grid p = 1170 * (1/grid p) by ring,inv_grid,inv_scale]
  linarith only [hi,eta_pos p]

def Certifies (p : ℕ) (R U : Mat8) (w : Code p) :=
  (∃ x : Domain, matrix8 x = output w) ∧ output w ∈ SU (Fin 8) ∧ QMat (output w) ∧
  (∃ e : ℚ, (e:ℝ) = energy p R w ∧ numeratorTest e = true) ∧
  ∃ b : ℚ, (b:ℝ) = bound p R (output w) ∧ ‖output w-U‖ ≤ (b:ℝ) ∧ (b:ℝ) < eta p

theorem proxy_round (hp : 1 ≤ p) (hin : ‖R-U‖ ≤ 1/2^(p+37))
    (hv : F (V-U) < eta p / 4096) {z : QIS63} {a : Packets p}
    (hz : (decode z).submatrix index.symm index.symm = V)
    (h : Matches p (table a) z) : ∃ q : Bool, Certifies p R U (q,a) := by
  obtain ⟨q,hw⟩ := round_factorization hz h
  have t := proxy_accepts hp hin hv hw
  obtain ⟨e,he⟩ := q_energy R (p:=p) (q,a)
  exact ⟨q,physical_word _,special_word _,q_output _,⟨e,he,(integer_iff _ _ _ he).mp t⟩,
    sound hin t⟩

def normalized (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ) := Vᴴ * V = 1 ∧ V.det = 1

theorem normalize {n : ℕ} {V : Proxy.M n} (h : certified V) :
    normalized (n+1) V := h

theorem normalized_cover (V : Mat8) (h : normalized 8 V) :
    ∃ x : Domain, matrix8 x = V := (matrix8_exact V).mpr h

/-- The regular proxy and the finite word belong to the same construction.
There is no search through Code p in this existence proof. -/
theorem proxy_certificate (hp : 1 ≤ p) {R U : Proxy.M 7} (hu : certified U)
    (hin : ‖R-U‖ ≤ 1/2^(p+37)) :
    ∃ (V : Proxy.M 7) (N : Proxy.Mat Proxy.G 7) (d : ℤ),
      regulated p V U X₀ Y₀ N d ∧ Physical.Regular (TransferK.blocks V) ∧ Witness V ∧
      ∃ (x : Domain) (w : Code p), matrix8 x = V ∧
        Matches p (table w.2) (pack (fields x)) ∧ Certifies p R U w := by
  obtain ⟨V,N,d,hv,hr,ht⟩ := ProxySelection.target p R U hu hin
  obtain ⟨x,hx⟩ := normalized_cover V (normalize hv.1)
  obtain ⟨a,ha⟩ := round_table p (pack (fields x))
  have hz : (decode (pack (fields x))).submatrix index.symm index.symm = V := by
    rw [decode_pack];exact hx
  obtain ⟨q,hq⟩ := proxy_round hp hin hv.2.1 hz ha
  exact ⟨V,N,d,hv,hr,ht,x,(q,a),hx,ha,hq⟩

end SU8.Encoding
