import SU8.TestStage

/-! Adaptive probing keeps two bits: whether a reply has been
accepted and whether that first reply was positive. The upper
bound accounts for every trial, including skipped trials. -/
open Polynomial
noncomputable section
open SU8.BitNetwork
namespace SU8.Circuit
set_option maxHeartbeats 950000

variable {S : Stage} {a b : Val S ℕ} {c d : Val S Bool} {z w : Val S ℤ}

variable {p q : Val S ℤ[X]} {k : S.Shape → ℕ}

open SU8.RootIsolation
variable {u v : Val S G} {l m : S.Shape → ℕ}

open SU8.IntegerProbe SU8.Refinement
variable {t t' : Val S (Option ℤ)} {f : Val S (ℕ → Option ℤ)}

def status {I : Type} (a : I → Option ℤ) : Bank I :=
  {fun x => (a x).isSome} ∪ ({fun x => decide (a x = some 1)} : Bank I)

theorem next_reply (f : ℕ → Option ℤ) (l : List ℕ) (j : ℕ) :
    first f (l++[j]) = if (first f l).isSome then first f l else f j := by
  induction l with
  | nil => cases e : f j <;> simp [first,e]
  | cons i l ih =>
    simp only [List.cons_append,first]
    cases f i
    · exact ih
    · rfl

theorem adaptive (h : Short S k)
    (e : ∀ r : State S, Response (loop S k r) (fun j x => f j.1 x j.2)) :
    B S (fun i x => decide (first (f i x) (List.range (k i)) = some 1)) := by
  let v (i : S.Shape) (j : ℕ) (x : S.In i) := first (f i x) (List.range j)
  let r : State S := ⟨fun i j => status (v i j),
    fun i j x => ((v i j x).isSome.toNat,(decide (v i j x = some 1)).toNat)⟩
  have b : Can S (fun i => r i (k i)) ∧ PairProgram S (fun i => r.pair i (k i)) := by
    apply execute_loop (r:=r) h
    · exact ⟨(B.const S false).build.both (B.const S false).build,
        Uniform.lit S 0,Uniform.lit S 0⟩
    let u : Val (loop S k r) (Option ℤ) := fun j => v j.1 j.2
    have s : B (loop S k r) (fun j x => (u j x).isSome) :=
      ⟨(current S k r).provides (fun _ => (join.mp (Feeds.refl _)).1),
        Uniform.reader Program.Frame.first (flag_width _) (fun _ _ => rfl)⟩
    have p : B (loop S k r) (fun j x => decide (u j x = some 1)) :=
      ⟨(current S k r).provides (fun _ => (join.mp (Feeds.refl _)).2),
        Uniform.reader Program.Frame.second (flag_width _) (fun _ _ => rfl)⟩
    have g := e r
    let w : Val (loop S k r) (Option ℤ) := fun j => v j.1 (j.2.val+1)
    have y (j : (loop S k r).Shape) (x : (loop S k r).In j) :
        w j x = if (u j x).isSome then u j x else f j.1 x j.2 := by
      dsimp only [u,w,v];rw [List.range_succ,next_reply]
    have s' : B (loop S k r) (fun j x => (w j x).isSome) := by
      apply (s.ite s g.flag).congr;intro j x;rw [y];split <;> rfl
    have p' : B (loop S k r) (fun j x => decide (w j x = some 1)) := by
      apply (s.ite p g.positive).congr;intro j x;rw [y];split <;> rfl
    exact ⟨s'.build.both p'.build,s'.program,p'.program⟩
  exact ⟨b.1.provides (fun _ => (join.mp (Feeds.refl _)).2),b.2.2⟩

def steps (k : ℕ) := Nat.log 2 k + 2

theorem Linear.steps (e : Linear S k) : Short S (fun i => Circuit.steps (k i)) := by
  obtain ⟨C,u⟩ := e.rounds.bound
  refine ⟨⟨C+1,fun i => ?_⟩,e.logs 2⟩
  have t := u i
  unfold Division.rounds at *
  unfold Circuit.steps
  rw [add_mul,one_mul]
  omega

theorem Linear.doubled (e : Linear S k) (h : ∀ i, 1 ≤ k i) (r : State S) :
    Linear (loop S (fun i => Circuit.steps (k i)) r) (fun j => 2^j.2.val) := by
  let T := loop S (fun i => Circuit.steps (k i)) r
  obtain ⟨C,u⟩ := (e.mul 2).bound
  have w (j : T.Shape) : 2^j.2.val ≤ C*T.bits j := by
    have d : j.2.val ∈ Doubling.rounds (k j.1) := List.mem_range.mpr j.2.isLt
    exact (Doubling.width (h j.1) d).trans (u j.1)
  have q : Uniform T (fun j _ => j.2.val) := by
    refine Uniform.reader (S:=T) Program.Frame.index ?_ (fun _ _ => rfl)
    exact FitsLinear.small (C:=C) (fun j _ => Nat.lt_two_pow_self.le.trans (w j))
  exact ⟨⟨C,w⟩,q.bin q .exp (FitsLinear.small (C:=C) (fun j _ => w j)) (fun _ _ => rfl)⟩

end SU8.Circuit
