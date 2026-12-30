import SU8.TransferK
import SU8.LegacySelection

/-! From a bounded input reply to an exact, regular, Gaussian rational
special unitary, including an actual real-frame CSD and a physical root. -/
open Matrix SU8.Proxy SU8.FixedProxy SU8.TransferK SU8.AxisTheorem
open SU8.Fiber SU8.Selection SU8.Marker SU8.Rotation SU8.Physical SU8.ParamLine
open scoped Matrix Matrix.L2OpNorm
noncomputable section
namespace SU8.ProxySelection

def Witness (V : M 7) : Prop :=
    ∃ (t : ℝ) (x : S2), 0 ≤ t ∧ Balanced (blocks V) (x,y t) ∧
      Pass generators (K (blocks V) (x,y t)) ∧
      ∃ (u : Angles) (A B P Q : M4), Un A ∧ Un B ∧ Un P ∧ Un Q ∧
        blocks V = (roll (half t))ᴴ * (diag2 A B * core (cc u) (ss u) * diag2 P Q) * (inFrame x)ᴴ ∧
        u.a+u.d = Real.pi/2 ∧ u.b+u.c = Real.pi/2 ∧
        B*Aᴴ = Polar.polar (K (blocks V) (x,y t)) ∧ Marker.F generators (B*Aᴴ) = 0

theorem witness {V : M 7} (h : good V) (hr : Regular (blocks V)) : Witness V := by
  have hv := TransferK.unitary h
  obtain ⟨t,x,ht,hb,hp⟩ := ParamLine.success hv hr generators
  refine ⟨t,x,ht,hb,hp,?_⟩
  simpa only [Complex.ofReal_one,one_smul] using
    reconstruct_real hv generators t x hb (a := 1) one_pos (by simpa using hp)

/-- No modular premise, simple-spectrum condition or choice of axes is
required from the caller. Finite enumeration is a separate theorem. -/
theorem target (p : ℕ) (R U : M 7) (u : certified U)
    (h : ‖R-U‖ ≤ 1 / 2^(p+37)) :
    ∃ (V : M 7) (N : Mat G 7) (d : ℤ),
      regulated p V U X₀ Y₀ N d ∧ Regular (blocks V) ∧ Witness V := by
  obtain ⟨s,hv,_,_,_,_,hr⟩ := three_tests p R U u h
  exact ⟨_,_,_,hv,hr,witness hv.1.1 hr⟩

end SU8.ProxySelection
