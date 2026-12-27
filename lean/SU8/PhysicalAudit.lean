import SU8.PhysicalTable

/-!
Exact correspondence between the compensated decoder and the physical table.
The two forms differ only by the stored output Z coordinate. The proof works
for every allowed tuple, including zero coordinates and both poles.
-/
open Matrix SU8.Word SU8.Reconstruct SU8.CenterBridge
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.PhysicalAudit

set_option maxHeartbeats 300000
set_option maxRecDepth 8000

theorem compensated_table (x : QIS63) :
    decode x = local8 x * suffix x * fixedC * prefix5 x := by
  let l (j : Fin 9) := localLetter (widen x) j.val
  change word [
    l 0,edge e12 (x.p12 0),edge e13 (x.p13 0),edge e23 (x.p23 0),
    l 1,edge e12 (x.p12 1),edge e13 (x.p13 1),edge e23 (x.p23 1),
    l 2,edge e12 (x.p12 2),edge e23 (x.p23 2),
    l 3,edge e12 (x.p12 3),edge e13 (x.p13 2),edge e23 (x.p23 3),
    l 4,edge e12 (x.p12 4),edge e13 (x.p13 3),edge e23 (x.p23 4),
    l 5,.compensation,edge e13 (x.p13 4),edge e23 (x.p23 5),
    l 6,edge e13 (x.p13 5),edge e23 (x.p23 6),
    l 7,edge e12 (x.p12 5),edge e13 (x.p13 6),edge e23 (x.p23 7),l 8] = _
  have h (i : Fin 9) : eval (l i) = K x i := all_locals x i
  have hf : eval .compensation = fixedC := rfl
  have h8 : K x 8 = local8 x := rfl
  simp only [word,Matrix.one_mul,h,hf,h8,suffix,prefix5,edge12,edge13,edge23,Matrix.mul_assoc]

def shift (x : QIS63) (a : Circle) : QIS63 := {x with outZ := times x.outZ a}

def restore (x : QIS63) := shift x (Reconstruct.flip quarter)
def pack (x : QIS63) := shift x quarter

theorem restore_pack (x : QIS63) : restore (pack x) = x := by
  have h : times (times x.outZ quarter) (Reconstruct.flip quarter) = x.outZ := by
    apply Subtype.ext
    change x.outZ.val * quarter.val * conj quarter.val = x.outZ.val
    rw [mul_assoc,mul_comm quarter.val,conj_unit,mul_one]
  unfold restore pack shift
  simp only [h]

theorem pack_restore (x : QIS63) : pack (restore x) = x := by
  have h : times (times x.outZ (Reconstruct.flip quarter)) quarter = x.outZ := by
    apply Subtype.ext
    change x.outZ.val * conj quarter.val * quarter.val = x.outZ.val
    rw [mul_assoc,conj_unit,mul_one]
  unfold restore pack shift
  simp only [h]

def changeOfPhase : QIS63 ≃ QIS63 where
  toFun := restore
  invFun := pack
  left_inv := pack_restore
  right_inv := restore_pack

def J := diag3 quarter oneC oneC

theorem suffix_commutes (x : QIS63) : Commute (suffix x) J := by
  have h (A B : M) : Commute (tensor 1 A B) J := by
    change tensor 1 A B * diag3 quarter oneC oneC = diag3 quarter oneC oneC * tensor 1 A B
    simp only [diag3,tensor_mul,rotZ_one,Matrix.mul_one,Matrix.one_mul]
  have h6 : Commute (K x 6) J := h (zeroZ (x.v2 6)) (Y x.y6)
  have h7 : Commute (K x 7) J := h (zeroZ (x.v2 7)) (Y x.y7)
  simp only [suffix,edge12,edge13,edge23]
  repeat' first | apply Commute.mul_left | exact h6 | exact h7 | exact edge_comm _ _ _ _ _

theorem outgoing (x : QIS63) : local8 (restore x) * J = local8 x := by
  change tensor (Y x.outY * rotZ (times x.outZ (Reconstruct.flip quarter)))
    (frame x.out2) (frame x.out3) * diag3 quarter oneC oneC = _
  rw [diag3,tensor_mul,← rotZ_mul,Matrix.mul_assoc,Matrix.mul_assoc,rotZ_inverse,
    Matrix.mul_one,rotZ_one,Matrix.mul_one,Matrix.mul_one]
  rfl

theorem shift_prefix (x : QIS63) : prefix5 (restore x) = prefix5 x := by
  have h0 : K (restore x) 0 = K x 0 := by simp [K,restore,shift]
  have h1 : K (restore x) 1 = K x 1 := by simp [K,restore,shift]
  have h2 : K (restore x) 2 = K x 2 := by simp [K,restore,shift]
  have h3 : K (restore x) 3 = K x 3 := by simp [K,restore,shift]
  have h4 : K (restore x) 4 = K x 4 := by simp [K,restore,shift]
  have h5 : K (restore x) 5 = K x 5 := by simp [K,restore,shift]
  have ha : (restore x).p12 = x.p12 := rfl
  have hb : (restore x).p13 = x.p13 := rfl
  have hc : (restore x).p23 = x.p23 := rfl
  simp only [prefix5,h0,h1,h2,h3,h4,h5,ha,hb,hc]

theorem shift_suffix (x : QIS63) : suffix (restore x) = suffix x := by
  have h6 : K (restore x) 6 = K x 6 := by simp [K,restore,shift]
  have h7 : K (restore x) 7 = K x 7 := by simp [K,restore,shift]
  have ha : (restore x).p12 = x.p12 := rfl
  have hb : (restore x).p13 = x.p13 := rfl
  have hc : (restore x).p23 = x.p23 := rfl
  simp only [suffix,h6,h7,ha,hb,hc]

/-- The physical matrix is the decoder matrix itself. In particular this
identity has neither a projective quotient nor an existential scalar. -/
theorem physical_restore (x : QIS63) : physical (restore x) = decode x := by
  rw [physical,shift_prefix,shift_suffix,compensated_table,fixed_angle,fixed_compensation]
  change local8 (restore x) * suffix x * (J * fixedC) * prefix5 x = _
  rw [← Matrix.mul_assoc _ J,Matrix.mul_assoc _ (suffix x) J,
      (suffix_commutes x).eq,← Matrix.mul_assoc _ J,outgoing]

theorem decode_pack (x : QIS63) : decode (pack x) = physical x := by
  rw [← physical_restore,restore_pack]

theorem physical_unitary (x : QIS63) :
    (physical x)ᴴ * physical x = 1 ∧ (physical x).det = 1 := by
  rw [← decode_pack];exact decode_special _

theorem physical_image : Set.range physical = Set.range decode := by
  ext U
  constructor
  · rintro ⟨x,rfl⟩;exact ⟨pack x,decode_pack x⟩
  · rintro ⟨x,rfl⟩;exact ⟨restore x,physical_restore x⟩

def evaluate (p : Domain) : Gate := physical (changeOfPhase (fields p))

theorem evaluator_eq (p : Domain) : evaluate p = decode (fields p) := physical_restore _

theorem evaluator_continuous : Continuous evaluate := by
  rw [show evaluate = fun p => decode (fields p) from funext evaluator_eq]
  exact domain_continuous

theorem evaluator_image : Set.range evaluate = Set.range decode := by
  rw [show evaluate = fun p => decode (fields p) from funext evaluator_eq]
  exact domain_exact

theorem exact_target (U : Gate) :
    (∃ p : Domain, evaluate p = U) ↔ ∃ x : QIS63, decode x = U :=
  Set.ext_iff.mp evaluator_image U

end SU8.PhysicalAudit
