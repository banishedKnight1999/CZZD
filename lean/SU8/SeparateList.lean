import SU8.DiskMatching
import SU8.DiskPrune

/-! Isolate distinct roots and identify their representatives at
greater precision. The implicit labels are used only in the proof. -/
open Polynomial SU8.IsolationDisk SU8.SpectrumHeight
noncomputable section
namespace SU8.RootIsolation
set_option maxHeartbeats 1000000

def initial (n v : ℕ) (p : ℤ[X]) :=
  prune (same n v (precision n v) (precision n v)) (accepted n v (precision n v) p)

def improve (n v : ℕ) (p : ℤ[X]) (x : G) (l : ℕ) :=
  ((accepted n v l p).find? (same n v (precision n v) l x)).getD default

def Represents (n v : ℕ) (p : ℤ[X]) (x : G) (z : ℂ) :=
  zeroAt p z ∧ dist (gridAt n v (precision n v) x) z < tick (precision n v)

variable {n v l : ℕ} {p : ℤ[X]} {x : G} {z : ℂ}

theorem Data.attach (d : Data n v p) (h : x ∈ initial n v p) :
    ∃ z, Represents n v p x z := d.nearest ((prune_sub _ _).subset h)

theorem Data.cover (d : Data n v p) (hn : 1 ≤ n) (hz : zeroAt p z) :
    ∃ x ∈ initial n v p, Represents n v p x z := by
  obtain ⟨y,hy,he⟩ := d.represent hz (precision n v)
  obtain ⟨a,ha,h⟩ := prune_mem _ (same_root le_rfl he he) hy
  obtain ⟨w,hw,e⟩ := d.attach ha
  have r := d.sound hn rfl le_rfl hz hw he e h
  exact ⟨a,ha,hz,r.symm ▸ e⟩

theorem Data.refined (d : Data n v p) (hn : 1 ≤ n)
    (h : Represents n v p x z) (hl : precision n v ≤ l) :
    dist (gridAt n v l (improve n v p x l)) z < tick l := by
  obtain ⟨a,ha,he⟩ := d.represent h.1 l
  have hf := find_good (l:=accepted n v l p) (g:=same n v (precision n v) l x)
    ⟨a,ha,same_root hl h.2 he⟩
  obtain ⟨t,ht,et⟩ := d.nearest hf.1
  rw [d.sound hn rfl hl h.1 ht h.2 et hf.2]
  exact et

theorem distinct (n v : ℕ) (p : ℤ[X]) :
    (initial n v p).Pairwise (fun x y => ∀ z,
      Represents n v p x z → ¬ Represents n v p y z) := by
  apply (prune_pairwise _ _).imp
  intro x y h z hx hy
  exact h (same_root le_rfl hx.2 hy.2)

end SU8.RootIsolation
