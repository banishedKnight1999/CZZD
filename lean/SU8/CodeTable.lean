import SU8.CodeFactors
import SU8.PhysicalCoverage

/-! The 42 points of the compensated table use 63 bounded integer
coordinates. The matrix estimate includes the two fixed local gates,
the compensated fixed coupling, and both output rotations on wire one. -/
open Matrix SU8.Word SU8.Reconstruct SU8.PhysicalAudit SU8.Budget SU8.Fiber
noncomputable section
namespace SU8.Encoding

abbrev Packets (p : ℕ) :=
  (Fin 4 → Block p 3) × (Fin 8 → Block p 2) × (Fin 5 → Block p 2) ×
  (Fin 4 → Block p 1) × (Fin 6 → Block p 1) × (Fin 7 → Block p 1) × (Fin 8 → Block p 1)

abbrev Code (p : ℕ) := Bool × Packets p
variable {p : ℕ}

def D3 (t : Block p 3) : Full := fullEquiv.symm (decodePoint t)
def D2 (t : Block p 2) : Reduced := reducedEquiv.symm (decodePoint t)
def D1 (t : Block p 1) : Circle := circleEquiv.symm (decodePoint t)
def table (a : Packets p) : QIS63 :=
  let (u,v,w,y,e,f,g) := a
  ⟨D3 (u 0),D3 (u 1),D3 (u 2),D3 (u 3),D2 ∘ v,D2 ∘ w,
   D1 (y 0),D1 (y 1),D1 (y 2),D1 (y 3),D1 ∘ e,D1 ∘ f,D1 ∘ g⟩

structure Matches (p : ℕ) (x y : QIS63) : Prop where
  in1 : Approx p (fullEquiv x.in1) (fullEquiv y.in1)
  mid3 : Approx p (fullEquiv x.mid3) (fullEquiv y.mid3)
  out2 : Approx p (fullEquiv x.out2) (fullEquiv y.out2)
  out3 : Approx p (fullEquiv x.out3) (fullEquiv y.out3)
  v2 : ∀ i, Approx p (reducedEquiv (x.v2 i)) (reducedEquiv (y.v2 i))
  v3 : ∀ i, Approx p (reducedEquiv (x.v3 i)) (reducedEquiv (y.v3 i))
  outY : Approx p (circleEquiv x.outY) (circleEquiv y.outY)
  outZ : Approx p (circleEquiv x.outZ) (circleEquiv y.outZ)
  y6 : Approx p (circleEquiv x.y6) (circleEquiv y.y6)
  y7 : Approx p (circleEquiv x.y7) (circleEquiv y.y7)
  p12 : ∀ i, Approx p (circleEquiv (x.p12 i)) (circleEquiv (y.p12 i))
  p13 : ∀ i, Approx p (circleEquiv (x.p13 i)) (circleEquiv (y.p13 i))
  p23 : ∀ i, Approx p (circleEquiv (x.p23 i)) (circleEquiv (y.p23 i))

theorem encode_group (p : ℕ) {α : Type} {d n : ℕ} (e : α ≃ Sphere d) (x : Fin n → α) :
    ∃ a : Fin n → Block p d, ∀ i,
      Approx p (e (e.symm (decodePoint (a i)))) (e (x i)) := by
  simp only [Equiv.apply_symm_apply]
  have h (i : Fin n) : ∃ t : Block p d, Approx p (decodePoint t) (e (x i)) :=
    round_sphere p _
  exact Classical.axiomOfChoice h

theorem round_table (p : ℕ) (x : QIS63) : ∃ a : Packets p, Matches p (table a) x := by
  obtain ⟨u,hu⟩ := encode_group p fullEquiv ![x.in1,x.mid3,x.out2,x.out3]
  obtain ⟨v,hv⟩ := encode_group p reducedEquiv x.v2
  obtain ⟨w,hw⟩ := encode_group p reducedEquiv x.v3
  obtain ⟨y,hy⟩ := encode_group p circleEquiv ![x.outY,x.outZ,x.y6,x.y7]
  obtain ⟨e,he⟩ := encode_group p circleEquiv x.p12
  obtain ⟨f,hf⟩ := encode_group p circleEquiv x.p13
  obtain ⟨g,hg⟩ := encode_group p circleEquiv x.p23
  exact ⟨(u,v,w,y,e,f,g),hu 0,hu 1,hu 2,hu 3,hv,hw,hy 0,hy 1,hy 2,hy 3,he,hf,hg⟩

variable {x y : QIS63}

theorem triple_near {A B C A' B' C' : M} {a b c : ℕ}
    (ha : Near p A A' a) (hb : Near p B B' b) (hc : Near p C C' c) :
    Near p (tensor A B C) (tensor A' B' C') (a+(b+c)) :=
  ha.tensor (hb.tensor hc)

set_option maxHeartbeats 1200000 in
theorem table_local (h : Matches p x y) (i : Fin 9) :
    Near p (K x i) (K y i) (![7,4,4,4,4,5,3,3,8] i) := by
  have I0 := Near.refl p (show Un (1 : M) by simp [Un])
  have G0 := Near.refl p (show Un middleG from unit_of_SU fixedG_su)
  fin_cases i <;> simp [K,local8]
  · exact triple_near (full_near h.in1) (red_near (h.v2 0)) (red_near (h.v3 0))
  · exact triple_near I0 (red_near (h.v2 1)) (red_near (h.v3 1))
  · exact triple_near I0 (red_near (h.v2 2)) (red_near (h.v3 2))
  · exact triple_near G0 (red_near (h.v2 3)) (red_near (h.v3 3))
  · exact triple_near I0 (red_near (h.v2 4)) (red_near (h.v3 4))
  · exact triple_near G0 (red_near (h.v2 5)) (full_near h.mid3)
  · exact triple_near I0 (red_near (h.v2 6)) (y_near h.y6)
  · exact triple_near I0 (red_near (h.v2 7)) (y_near h.y7)
  · exact triple_near ((y_near h.outY).mul (z_near h.outZ)) (full_near h.out2) (full_near h.out3)

set_option maxHeartbeats 1200000 in
theorem table_error (h : Matches p x y) : Near p (decode x) (decode y) 63 := by
  have L := table_local h
  have A (i : Fin 6) : Near p (E12 (x.p12 i)) (E12 (y.p12 i)) 1 := by
    rw [edge12,edge12]; exact zz_near _ (h.p12 i)
  have B (i : Fin 7) : Near p (E13 (x.p13 i)) (E13 (y.p13 i)) 1 := by
    rw [edge13,edge13]; exact zz_near _ (h.p13 i)
  have C (i : Fin 8) : Near p (E23 (x.p23 i)) (E23 (y.p23 i)) 1 := by
    rw [edge23,edge23]; exact zz_near _ (h.p23 i)
  have E := Near.refl p (unit_of_SU fixedC_su)
  have p5 := (L 5).mul (((C 4).mul (B 3)).mul (A 4))
  have p4 := (p5.mul (L 4)).mul (((C 3).mul (B 2)).mul (A 3))
  have p3 := (p4.mul (L 3)).mul ((C 2).mul (A 2))
  have p2 := (p3.mul (L 2)).mul (((C 1).mul (B 1)).mul (A 1))
  have p1 := (p2.mul (L 1)).mul (((C 0).mul (B 0)).mul (A 0))
  have s8 := ((C 7).mul (B 6)).mul (A 5)
  have s7 := (s8.mul (L 7)).mul ((C 6).mul (B 5))
  have s6 := (s7.mul (L 6)).mul ((C 5).mul (B 4))
  rw [compensated_table,compensated_table]
  exact (((L 8).mul s6).mul E).mul (p1.mul (L 0))

end SU8.Encoding
