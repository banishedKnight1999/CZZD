import SU8.CodeRational

/-! A single exact integer inequality decides whether the output passes
the verifier. The integer cutoff is independent of p after scaling. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Budget
noncomputable section
namespace SU8.Encoding

variable {p : ℕ}

theorem q_local (a : Packets p) (i : Fin 9) : QMat (K (table a) i) := by
  rcases a with ⟨u,v,w,y,e,f,g⟩
  have I0 : QMat (1 : M) := QMat.one
  fin_cases i <;> simp [K,local8,table]
  · exact (q_full _).tensor ((q_red _).tensor (q_red _))
  · exact I0.tensor ((q_red _).tensor (q_red _))
  · exact I0.tensor ((q_red _).tensor (q_red _))
  · exact q_middle.tensor ((q_red _).tensor (q_red _))
  · exact I0.tensor ((q_red _).tensor (q_red _))
  · exact q_middle.tensor ((q_red _).tensor (q_full _))
  · exact I0.tensor ((q_red _).tensor (q_y _))
  · exact I0.tensor ((q_red _).tensor (q_y _))
  · exact ((q_y _).mul (q_z _)).tensor ((q_full _).tensor (q_full _))

theorem q_decode (a : Packets p) : QMat (decode (table a)) := by
  have L := q_local a
  have A (i : Fin 6) : QMat (E12 ((table a).p12 i)) := by rw [edge12];exact q_edge _ _
  have B (i : Fin 7) : QMat (E13 ((table a).p13 i)) := by rw [edge13];exact q_edge _ _
  have C (i : Fin 8) : QMat (E23 ((table a).p23 i)) := by rw [edge23];exact q_edge _ _
  have p5 := (L 5).mul (((C 4).mul (B 3)).mul (A 4))
  have p4 := (p5.mul (L 4)).mul (((C 3).mul (B 2)).mul (A 3))
  have p3 := (p4.mul (L 3)).mul ((C 2).mul (A 2))
  have p2 := (p3.mul (L 2)).mul (((C 1).mul (B 1)).mul (A 1))
  have p1 := (p2.mul (L 1)).mul (((C 0).mul (B 0)).mul (A 0))
  have s8 := ((C 7).mul (B 6)).mul (A 5)
  have s7 := (s8.mul (L 7)).mul ((C 6).mul (B 5))
  have s6 := (s7.mul (L 6)).mul ((C 5).mul (B 4))
  rw [compensated_table]
  have h : QMat (local8 (table a)) := L 8
  exact ((h.mul s6).mul q_fixed).mul (p1.mul (L 0))

theorem q_output (w : Code p) : QMat (output w) := by
  have h : QMat (signedTable w) := by
    unfold signedTable
    split;exact (q_decode _).neg;exact q_decode _
  exact fun i j => h _ _

theorem q_input (p : ℕ) (R : Mat8) : QMat (inputGrid p R) := by
  intro i j
  exact ⟨(QR.ofInt _).div (QR.two.pow _),(QR.ofInt _).div (QR.two.pow _)⟩

def energy (p : ℕ) (R : Mat8) (w : Code p) : ℝ := scale p ^ 2 * F (output w - inputGrid p R) ^ 2

theorem q_energy (R : Mat8) (w : Code p) : QR (energy p R w) := by
  rw [energy,F_sq]
  apply (QR.pow (QR.two.pow _) 2).mul
  apply QR.sum;intro i
  apply QR.sum;intro j
  have a := (q_output w i j).sub (q_input p R i j)
  rw [Complex.sq_norm,Complex.normSq_apply]
  exact (a.1.mul a.1).add (a.2.mul a.2)

theorem q_bound (R : Mat8) (w : Code p) : QR (bound p R (output w)) :=
  ((QR.ofNat _).div (QR.two.pow _)).add
    ((show QR 140 from by simpa using QR.ofNat 140).div (QR.two.pow _))

theorem cutoff (p k : ℕ) :
    (k:ℝ)/scale p + 140/grid p < eta p ↔ k ≤ 131071 := by
  rw [show (k:ℝ)/scale p = k*(1/scale p) by ring,
      show 140/grid p = 140*(1/grid p) by ring, inv_scale,inv_grid]
  rw [show (k:ℝ)*(eta p/2^17) + 140*(eta p/2^44) =
      (k / 2^17 + 140 / 2^44)*eta p by ring,
      mul_lt_iff_lt_one_left (eta_pos _)]
  constructor
  · intro h
    have hn : (k:ℝ) < 131072 := by linarith
    have hk : k < 131072 := by exact_mod_cast hn
    omega
  · intro h
    have hn : (k:ℝ) ≤ 131071 := by exact_mod_cast h
    linarith

theorem accept_sq (p : ℕ) (R : Mat8) (w : Code p) :
    Accept p R w ↔ energy p R w ≤ (131071:ℝ)^2 := by
  rw [Accept,bound,certificate,cutoff,ceiling_test (scale_pos p).le (sq_nonneg _)]
  norm_num [energy]

def numeratorTest (q : ℚ) : Bool :=
  decide (q.num ≤ 131071^2 * (q.den:ℤ))

theorem integer_iff (p : ℕ) (R : Mat8) (w : Code p) {q : ℚ} (h : (q:ℝ) = energy p R w) :
    Accept p R w ↔ numeratorTest q = true := by
  rw [accept_sq,← h,Rat.cast_def,div_le_iff₀ (by exact_mod_cast q.den_pos : (0:ℝ) < q.den),
    numeratorTest,decide_eq_true_eq]
  exact_mod_cast Iff.rfl

end SU8.Encoding
