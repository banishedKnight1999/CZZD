import SU8.LeftParity
import SU8.Sectors

/-! # From the spin pair to the controlled conjugate pair
The diagonal phase is selected before the meridian. Thus the right triple
can use that phase to supply the meridian without a fixed point argument. -/
open Matrix SU8.Fiber SU8.Word SU8.Cartan
open SU8.Reconstruct SU8.CenterBridge SU8.AxisPlane SU8.Sectors
open scoped ComplexConjugate Kronecker
noncomputable section
namespace SU8.LeftBorder

theorem su_trans {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (ha : A ∈ SU ι) : Aᵀ ∈ SU ι := by
  rw [← bar_adj]; exact bar_su (su_adj ha)

theorem su_basis (ξ r : Circle) : basis ξ r ∈ SU B := su_mul (su_z _) (su_frame _)

theorem su_twist (ξ η r t a : Circle) : twist ξ η r t a ∈ SU P := by
  have h : twoBasis ξ η r t ∈ SU P := tensor_su (su_basis _ _) (su_basis _ _)
  exact su_mul (su_mul h (zzSU a)) (su_adj h)

theorem spin_dual {A : Single} (ha : A ∈ SU B) :
    pauliY * Aᵀ = Aᴴ * pauliY := by
  rw [spin_form ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,pauliY,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def] <;> ring

theorem spin_dual_pair {A B' : Single} (ha : A ∈ SU B) (hb : B' ∈ SU B) :
    J * (A ⊗ₖ B')ᵀ = (A ⊗ₖ B')ᴴ * J := by
  have ht : (A ⊗ₖ B')ᵀ = Aᵀ ⊗ₖ B'ᵀ := rfl
  rw [ht,J,tensor_adj,← mul_kronecker_mul,← mul_kronecker_mul,spin_dual ha,spin_dual hb]

theorem twist_spin (ξ η r t a : Circle) :
    J * ((twist ξ η r t a)ᴴ)ᵀ = (twist ξ η r t a)ᴴ * J := by
  let C := twoBasis ξ η r t
  have h : J * Cᵀ = Cᴴ * J := spin_dual_pair (su_basis _ _) (su_basis _ _)
  have h' : J * (Cᴴ)ᵀ = C * J := by
    have e := spin_dual_pair (su_adj (su_basis ξ r)) (su_adj (su_basis η t))
    rw [← tensor_adj,conjTranspose_conjTranspose] at e
    exact e
  have hz : (zz2 a)ᴴ = zz2 (Reconstruct.flip a) := by
    rw [zz2,zz2,diagonal_conjTranspose]
    apply congrArg diagonal
    funext i
    by_cases hi : i.1 = i.2 <;> simp [hi,Reconstruct.flip,Complex.star_def]
  have ht : (zz2 (Reconstruct.flip a))ᵀ = zz2 (Reconstruct.flip a) := diagonal_transpose _
  change J * ((C * zz2 a * Cᴴ)ᴴ)ᵀ = (C * zz2 a * Cᴴ)ᴴ * J
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hz,
    transpose_mul,transpose_mul,ht,← Matrix.mul_assoc,← Matrix.mul_assoc,h']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J (zz2 _),zz_comm,Matrix.mul_assoc,h]

theorem axis_end {A : Single} (ha : A ∈ SU B) (p : Circle) :
    let G := pauliY * (A * eqAxis p * Aᴴ)
    G ∈ SU B ∧ Gᵀ = G := by
  let z : Circle := ⟨-Complex.I * p.val,by simp [norm_mul,p.property]⟩
  have he : pauliY * eqAxis p = rotZ z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliY,eqAxis,z,rotZ,diagonal_apply,pick,Matrix.mul_apply,
        Fin.sum_univ_two,Complex.star_def]
  have hd := spin_dual (su_trans ha)
  rw [transpose_transpose,show (Aᵀ)ᴴ = (Aᴴ)ᵀ from rfl] at hd
  dsimp only
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hd,Matrix.mul_assoc _ pauliY,he]
  exact ⟨su_mul (su_mul (su_trans (su_adj ha)) (su_z z)) (su_adj ha),by
    rw [transpose_mul,transpose_mul,transpose_transpose,z_sym,Matrix.mul_assoc]⟩

theorem spin_correct (Q₀ Q₁ F : Pair) (v ξ η r t a : Circle) :
    let K := J * Q₀ᵀ * Fᴴ * Q₁
    let X := Q₀ * zz2 v * (twist ξ η r t a)ᴴ
    let Y := Q₁ * zz2 v * (twist ξ η r t a)ᴴ
    J * Xᵀ * Fᴴ * Y =
      (twist ξ η r t a)ᴴ * (zz2 v * K * zz2 v) * (twist ξ η r t a)ᴴ := by
  have ht : (zz2 v)ᵀ = zz2 v := diagonal_transpose _
  dsimp only
  rw [transpose_mul,transpose_mul,ht,← Matrix.mul_assoc J,twist_spin]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J (zz2 v),zz_comm,Matrix.mul_assoc]

theorem undo_spin {X Y F H : Pair} (hx : X ∈ SU P) (hf : F ∈ SU P)
    (he : J * Xᵀ * Fᴴ * Y = H) : Y = F * (Xᵀ)ᴴ * (J * H) := by
  have hj : Jᴴ = J := by
    have hy : pauliYᴴ = pauliY := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY,Complex.star_def]
    rw [J,tensor_adj,hy]
  have hJJ : J * J = 1 := by simpa only [Un,hj] using (cert.mp jSU).1
  have ht := un_of_su (su_trans hx)
  rw [← he]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J J,hJJ,Matrix.one_mul,← Matrix.mul_assoc (Xᵀ)ᴴ Xᵀ,
    show (Xᵀ)ᴴ * Xᵀ = 1 from ht,Matrix.one_mul,
    ← Matrix.mul_assoc,(un_of_su hf).right,Matrix.one_mul]

/-- Matrix identity (7.11). The second axis meridian may depend on the
diagonal phase. No nondegeneracy conditions are needed. -/
theorem conjugate_pair {Q₀ Q₁ : Pair} {F₀ F₁ : Single}
    (h₀ : Q₀ ∈ SU P) (h₁ : Q₁ ∈ SU P) (hf : F₀ ∈ SU B) (hg : F₁ ∈ SU B)
    (hs : let K := J * Q₀ᵀ * (F₀ ⊗ₖ F₁)ᴴ * Q₁
          K = J * Kᵀ * J) :
    ∃ v : Circle, ∀ η : Circle, ∃ (ξ r t a : Circle) (G₀ G₁ : Single),
      G₀ ∈ SU B ∧ G₁ ∈ SU B ∧ G₀ᵀ = G₀ ∧ G₁ᵀ = G₁ ∧
      Q₁ * zz2 v * (twist ξ η r t a)ᴴ =
      (F₀ ⊗ₖ F₁) * ((Q₀ * zz2 v * (twist ξ η r t a)ᴴ)ᵀ)ᴴ * (G₀ ⊗ₖ G₁) := by
  have hF := tensor_su hf hg
  have hK := su_mul (su_mul (su_mul jSU (su_trans h₀)) (su_adj hF)) h₁
  obtain ⟨v,hv,hv',hv''⟩ := makeV hK hs
  refine ⟨v,fun η => ?_⟩
  obtain ⟨ξ,r,t,a,p,q,A,B',ha,hb,he⟩ := meridian hv hv' hv'' η
  have hx := su_mul (su_mul h₀ (zzSU v)) (su_adj (su_twist ξ η r t a))
  have hy := undo_spin hx hF ((spin_correct Q₀ Q₁ (F₀ ⊗ₖ F₁) v ξ η r t a).trans he)
  rw [J,← mul_kronecker_mul] at hy
  exact ⟨ξ,r,t,a,_,_,(axis_end ha p).1,(axis_end hb q).1,
    (axis_end ha p).2,(axis_end hb q).2,hy⟩

/-- Matrix identity (7.12) with explicit boundary coordinates. -/
theorem left_pair {Q₀ Q₁ : Pair} {F₀ F₁ : Single}
    (h₀ : Q₀ ∈ SU P) (h₁ : Q₁ ∈ SU P) (hf : F₀ ∈ SU B) (hg : F₁ ∈ SU B)
    (hgs : F₁ᵀ = F₁)
    (hs : let K := J * Q₀ᵀ * (F₀ ⊗ₖ F₁)ᴴ * Q₁
          K = J * Kᵀ * J) :
    ∃ v : Circle, ∀ η : Circle, ∃ (ξ r t a : Circle) (A : Pair) (e : Circle)
      (L₀ L₁ R₀ R₁ : Single), A ∈ SU P ∧
      L₀ ∈ SU B ∧ L₁ ∈ SU B ∧ R₀ ∈ SU B ∧ R₁ ∈ SU B ∧
      Q₀ * zz2 v * (twist ξ η r t a)ᴴ = (L₀ ⊗ₖ L₁) * A * (R₀ ⊗ₖ R₁) ∧
      Q₁ * zz2 v * (twist ξ η r t a)ᴴ =
        (L₀ ⊗ₖ L₁) * ((y e ⊗ₖ (1:Single)) * (Aᵀ)ᴴ) * (R₀ ⊗ₖ R₁) := by
  obtain ⟨v,hv⟩ := conjugate_pair h₀ h₁ hf hg hs
  refine ⟨v,fun η => ?_⟩
  obtain ⟨ξ,r,t,a,G₀,G₁,hx,hy,hx',hy',he⟩ := hv η
  have h := su_mul (su_mul h₀ (zzSU v)) (su_adj (su_twist ξ η r t a))
  exact ⟨ξ,r,t,a,remove_ends h hf hg hgs hx hy hx' hy' he⟩

end SU8.LeftBorder
