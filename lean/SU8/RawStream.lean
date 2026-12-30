import SU8.RawRationals

/-! Stream the rational fields once. The charge includes copying every padded output bit. -/
open SU8.Net SU8.Generator
namespace SU8.Serial
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {L p k n w : ℕ}
def unpack (w : ℕ) : ℕ → List Bool → Read
  | 0,b => ⟨[],b,0⟩
  | n+1,b =>
    let a := readQ w b
    let t := unpack w n a.rest
    ⟨a.value ++ t.value,t.rest,a.work+t.work+3*w⟩

theorem unpack_spec (w : ℕ) (q : List ℚ) (u : List Bool)
    (h : (q.flatMap packQ).length ≤ w) :
    unpack w q.length (q.flatMap packQ ++ u) =
      ⟨q.flatMap (spread w),u,2*(q.flatMap packQ).length+q.length*(8*w)⟩ := by
  induction q with
  | nil => simp [unpack]
  | cons x q ih =>
    rw [List.flatMap_cons,List.length_append] at h
    rw [List.length_cons,List.flatMap_cons,List.append_assoc,unpack,
      readQ_spec _ _ _ (by omega),ih (by omega),List.flatMap_cons,List.length_append]
    congr 1
    ring

theorem packQ_bound {q : List ℚ} {x : ℚ} (h : x ∈ q) :
    (packQ x).length ≤ (q.flatMap packQ).length := by
  induction q with
  | nil => simp at h
  | cons a q ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|e
    · omega
    exact (ih e).trans (Nat.le_add_left _ _)

theorem spread_length (w : ℕ) (x : ℚ) : (spread w x).length = 3*w := by
  simp only [spread,List.length_append,bits_length]
  omega

theorem stream_length (w : ℕ) (q : List ℚ) :
    (q.flatMap (spread w)).length = q.length*(3*w) := by
  induction q with
  | nil => simp
  | cons a q ih =>
    rw [List.flatMap_cons,List.length_append,spread_length,ih,List.length_cons]
    ring

theorem spread_get (w : ℕ) (x : ℚ) (s : Fin 3) (d : Fin w) :
    (spread w x)[s.val*w+d.val]? = some ((component x s).testBit d.val) := by
  have one (m : ℕ) : (bits w m)[d.val]? = some (m.testBit d.val) := by
    rw [bits,List.getElem?_ofFn,dif_pos d.isLt]
  rw [spread,List.append_assoc]
  fin_cases s
  · change (_ ++ _)[0*w+d.val]? = _
    rw [zero_mul,zero_add,List.getElem?_append_left (by rw [bits_length];exact d.isLt)]
    exact one _
  · change (_ ++ _)[1*w+d.val]? = _
    rw [one_mul,List.getElem?_append_right (by rw [bits_length];omega),
      bits_length,Nat.add_sub_cancel_left,List.getElem?_append_left (by rw [bits_length];omega)]
    exact one _
  change (_ ++ _)[2*w+d.val]? = _
  rw [List.getElem?_append_right (by rw [bits_length];omega),bits_length,
    List.getElem?_append_right (by rw [bits_length];omega),bits_length,
    show 2*w+d.val-w-w = d.val by omega]
  exact one _

theorem stream_get {q : List ℚ} {j : ℕ} {x : ℚ} (hx : q[j]? = some x)
    (s : Fin 3) (d : Fin w) :
    (q.flatMap (spread w))[j*(3*w)+s.val*w+d.val]? =
      some ((component x s).testBit d.val) := by
  have hd : s.val*w+d.val < 3*w := by
    have h : (s.val+1)*w ≤ 3*w := Nat.mul_le_mul_right w s.isLt
    rw [add_mul,one_mul] at h
    omega
  induction q generalizing j with
  | nil => simp at hx
  | cons a q ih =>
    rw [List.flatMap_cons]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
      rw [zero_mul,zero_add,List.getElem?_append_left (by rw [spread_length];exact hd),hx]
      exact spread_get w x s d
    | succ j =>
      rw [List.getElem?_cons_succ] at hx
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [spread_length];omega),spread_length,
        show j*(3*w)+3*w+s.val*w+d.val-3*w = j*(3*w)+s.val*w+d.val by omega]
      exact ih hx

end SU8.Serial
