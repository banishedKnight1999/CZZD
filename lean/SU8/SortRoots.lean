import SU8.IsolationDisk

/-! Filter and sort by the rational disk data, then relate the
resulting approximation streams to the abstract queue. -/
open SU8.Compiler SU8.Refinement SU8.PolynomialProgram SU8.GridInterpolant
open SU8.ReducedTransfer Polynomial
noncomputable section
namespace SU8.IsolationDisk
set_option maxHeartbeats 1000000

def before (a b : Disk) := decide (a.re ≤ b.re)
def byReal (l : List Disk) := (l.filter meets).mergeSort before
def centres (l : List Disk) := (byReal l).map Disk.centre

structure Complete (p : ℤ[X]) (l : List Disk) (u : Disk → ℂ) : Prop where
  valid : ∀ a ∈ l, Isolates p a (u a)
  covers : ∀ z, zeroAt p z → ∃ a ∈ l, u a = z
  unique : (l.map u).Nodup

variable {p : ℤ[X]} {l : List Disk} {u : Disk → ℂ} {s : Source}

theorem kept (t : Complete p l u) (hp : 0 < p.natDegree) (a : Disk) :
    a ∈ byReal l ↔ a ∈ l ∧ (u a).im = 0 := by
  rw [byReal,List.mem_mergeSort,List.mem_filter]
  exact and_congr_right (fun ha => (t.valid a ha).test hp)

def roots (l : List Disk) (u : Disk → ℂ) := (byReal l).map (fun a => (u a).re)

theorem sorted (t : Complete p l u) (hp : 0 < p.natDegree) :
    List.Sorted (· < ·) (roots l u) := by
  have s : (byReal l).Pairwise (fun a b => before a b = true) := by
    apply List.sorted_mergeSort
    · intro a b c
      simp only [before,decide_eq_true_eq]
      exact le_trans
    · intro a b
      simp only [Bool.or_eq_true,before,decide_eq_true_eq]
      exact le_total _ _
  have n : ((byReal l).map u).Nodup :=
    ((List.mergeSort_perm (l.filter meets) before).map u).nodup_iff.mpr
      (t.unique.sublist ((List.filter_sublist (p:=meets) (l:=l)).map u))
  have d := List.pairwise_map.mp (show ((byReal l).map u).Pairwise (· ≠ ·) from n)
  refine List.pairwise_map.mpr ((s.and d).imp_of_mem ?_)
  intro a b ha hb hab
  obtain ⟨a₀,az⟩ := (kept t hp a).mp ha
  obtain ⟨b₀,bz⟩ := (kept t hp b).mp hb
  exact strictly (t.valid _ a₀) (t.valid _ b₀) hp az bz hab.2 (of_decide_eq_true hab.1)

theorem list_eq (h : Agrees s) (m : s.branches)
    (t : Complete (equation s) l u) : roots l u = queue s := by
  have hp : 0 < (equation s).natDegree := by rw [degree h m];decide
  have a := sorted t hp
  have b : List.Sorted (· < ·) (queue s) := Finset.sort_sorted_lt _
  refine List.eq_of_perm_of_sorted ((List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr ?_) a b
  intro x
  rw [roots,List.mem_map,← root_iff h m,← real_zero]
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨e,r⟩ := (kept t hp d).mp hd
    rw [real_axis r]
    exact (t.valid d e).root
  · intro e
    obtain ⟨d,hd,he⟩ := t.covers _ e
    exact ⟨d,(kept t hp d).mpr ⟨hd,by rw [he];rfl⟩,by rw [he];rfl⟩

theorem streams (t : Complete p l u) :
    List.Forall₂ Accurate (centres l) (roots l u) := by
  have a : ∀ d ∈ byReal l, Accurate d.centre (u d).re := by
    intro d hd
    rw [byReal,List.mem_mergeSort,List.mem_filter] at hd
    exact (t.valid d hd.1).refine
  unfold centres roots
  generalize byReal l = r at *
  induction r with
  | nil => exact .nil
  | cons d r ih => exact .cons (a d (by simp)) (ih fun y hy => a y (List.mem_cons_of_mem d hy))

theorem links (h : Agrees s) (m : s.branches) (t : Complete (equation s) l u) :
    List.Forall₂ Accurate (centres l) (queue s) := (list_eq h m t) ▸ streams t

end SU8.IsolationDisk
