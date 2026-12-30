import SU8.SeparateList
import SU8.MeshRound

/-! Fixed-degree complex isolation and refinement from integer
coefficients. The program computes the disk list and any requested
digit using integer tests, without receiving roots or root counts. -/
open Polynomial SU8.IsolationDisk SU8.SpectrumHeight SU8.IntegerProbe SU8.Refinement
noncomputable section
namespace SU8.RootIsolation
set_option maxHeartbeats 1000000

def extra (n v κ : ℕ) := precision n v + (κ+1)

def digits (n v : ℕ) (p : ℤ[X]) (x : G) : Digits := fun κ =>
  let l := extra n v κ
  digit (improve n v p x l).re (bits n v l) κ

def disk (n v : ℕ) (p : ℤ[X]) (x : G) : Disk :=
  let m := precision n v
  ⟨x.re/2^(bits n v m),x.im/2^(bits n v m),1/2^m,stream (digits n v p x)⟩

def isolate (n v : ℕ) (p : ℤ[X]) := (initial n v p).map (disk n v p)

variable {n v : ℕ} {p : ℤ[X]} {x : G} {z : ℂ}

theorem centre (n v : ℕ) (p : ℤ[X]) (x : G) :
    base (disk n v p x) = gridAt n v (precision n v) x := by
  apply Complex.ext
  · simp only [base,disk,gridAt,re]
    push_cast
    rfl
  · simp only [base,disk,gridAt,im]
    push_cast
    rfl

theorem Data.digit_spec (d : Data n v p) (hn : 1 ≤ n) (h : Represents n v p x z) :
    Accurate (stream (digits n v p x)) z.re := by
  intro κ
  let l := extra n v κ
  have g := d.refined hn h (show precision n v ≤ l by unfold l extra;omega)
  have w := (Complex.abs_re_le_norm _).trans g.le
  rw [Complex.sub_re,gridAt,re] at w
  rw [stream]
  push_cast
  exact digit_correct _ _ κ (w.trans (tick_le (by unfold l extra;omega)))

theorem Data.isolation (d : Data n v p) (hn : 1 ≤ n) (h : Represents n v p x z) :
    Isolates p (disk n v p x) z := by
  refine ⟨h.1,?_,?_,d.digit_spec hn h⟩
  · rw [centre]
    simp only [disk,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
    exact h.2.le
  · intro w hw he
    rw [d.degree]
    simp only [disk,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
    exact separate d.degree d.nonzero d.positive d.small h.1 hw he

theorem Data.complete (d : Data n v p) (hn : 1 ≤ n) :
    Complete p (isolate n v p) (label p) := by
  have hd : 0 < p.natDegree := by rw [d.degree];exact hn
  constructor
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz⟩ := d.attach hu
    have h := d.isolation hn hz
    rw [id_disk hd h]
    exact h
  · intro z hz
    obtain ⟨u,hu,h⟩ := d.cover hn hz
    exact ⟨_,List.mem_map_of_mem hu,id_disk hd (d.isolation hn h)⟩
  · rw [isolate,List.map_map,List.Nodup,List.pairwise_map]
    refine (distinct n v p).imp_of_mem ?_
    intro a b ha hb u e
    obtain ⟨z,hz⟩ := d.attach ha
    obtain ⟨w,hw⟩ := d.attach hb
    change label p (disk n v p a) = label p (disk n v p b) at e
    rw [id_disk hd (d.isolation hn hz),id_disk hd (d.isolation hn hw)] at e
    exact u _ hz (e.symm ▸ hw)

end SU8.RootIsolation
