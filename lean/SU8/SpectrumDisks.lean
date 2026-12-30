import SU8.DyadicDisk

/-! Specification of the isolation output. A unique root attached
to each disk is used for correctness, never by the sorting or sign
test. The reference list is defined on the finite complex spectrum. -/
open Polynomial SU8.RootFamily SU8.SpectrumHeight SU8.IntegerProbe SU8.Refinement
noncomputable section
namespace SU8.IsolationDisk
set_option maxHeartbeats 900000

def label (p : ℤ[X]) (a : Disk) : ℂ := Classical.epsilon (Isolates p a)

variable {p : ℤ[X]} {n v : ℕ}

theorem id_disk (hd : 0 < p.natDegree) {a : Disk} {z : ℂ} (hz : Isolates p a z) :
    label p a = z := single hd (Classical.epsilon_spec (show ∃ w, Isolates p a w from ⟨_,hz⟩)) hz

def spectrum (p : ℤ[X]) :=
  (p.map (Int.castRingHom ℂ)).roots.toFinset.toList

theorem in_spectrum (hp : p ≠ 0) (z : ℂ) : z ∈ spectrum p ↔ zeroAt p z := by
  have he : p.map (Int.castRingHom ℂ) ≠ 0 :=
    fun he => hp (Polynomial.map_injective (Int.castRingHom ℂ) (Int.cast_injective (α:=ℂ))
      (he.trans (Polynomial.map_zero _).symm))
  rw [spectrum,Finset.mem_toList,Multiset.mem_toFinset,mem_roots he,IsRoot.def,eval_map]
  rfl

theorem length (p : ℤ[X]) : (spectrum p).length ≤ p.natDegree := by
  rw [spectrum,Finset.length_toList]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem from_spectrum (hd : 0 < p.natDegree) (f : ℂ → Disk)
    (hf : ∀ z, zeroAt p z → Isolates p (f z) z) :
    Complete p ((spectrum p).map f) (label p) := by
  have hp := ne_zero_of_natDegree_gt hd
  have he : ∀ z ∈ spectrum p, label p (f z) = z := fun z hz =>
    id_disk hd (hf z ((in_spectrum hp z).mp hz))
  constructor
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    rw [he z hz]
    exact hf z ((in_spectrum hp z).mp hz)
  · intro z hz
    have h := (in_spectrum hp z).mpr hz
    exact ⟨f z,List.mem_map_of_mem h,he _ h⟩
  · have e : ((spectrum p).map f).map (label p) = spectrum p := by
      rw [List.map_map]
      exact List.map_congr_left he |>.trans (List.map_id _)
    rw [e]
    exact Finset.nodup_toList _

def reference (n v : ℕ) (p : ℤ[X]) :=
  (spectrum p).map (fun z => make (precision n v) (mesh z.re) (mesh z.im))

theorem reference_spec (hd : 0 < p.natDegree) (hn : p.natDegree = n)
    (hv : 1 ≤ v) (hs : small p v) : Complete p (reference n v p) (label p) :=
  from_spectrum hd _ (fun _ hz => isolates hn (ne_zero_of_natDegree_gt hd) hv hs hz
    (mesh_accurate _) (mesh_accurate _))

theorem reference_count (p : ℤ[X]) (n v : ℕ) :
    (reference n v p).length ≤ p.natDegree := by
  rw [reference,List.length_map];exact length _

end SU8.IsolationDisk
