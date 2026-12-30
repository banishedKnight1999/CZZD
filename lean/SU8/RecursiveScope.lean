import SU8.GenerateMany

/-! A recurrence carries one changing argument. The invariant specifies the
allowable values at each level. Only the immediately preceding level is callable. -/
open SU8.Board
namespace SU8.Generator
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

variable {m n x y : ℕ} {I K : Type}
variable {s : World} {a b c d w : Amount s} {f g h : Family s}
structure Rule (s : World) where
  count : Amount s
  value : s.Input → ℕ → ℕ → Sheet
  valid : s.Input → ℕ → ℕ → Prop

structure Initial {s : World} (r : Rule s) where
  i : s.Input
  x : ℕ
  ok : r.valid i 0 x

structure Level {s : World} (r : Rule s) where
  i : s.Input
  j : ℕ
  x : ℕ
  lt : j < r.count i
  ok : r.valid i (j+1) x

def Rule.base (r : Rule s) : World where
  Input := Initial r
  Key := Option s.Key
  size u := s.size u.i
  env u := push (s.env u.i) u.x
  accept _ _ := False
  prior _ _ := .empty

def Rule.step (r : Rule s) : World where
  Input := Level r
  Key := Option (Option s.Key)
  size u := s.size u.i
  env u := push (push (s.env u.i) u.x) u.j
  accept u := r.valid u.i u.j
  prior u := r.value u.i u.j

theorem Num.base (v : Num s a) (r : Rule s) : Num r.base (fun u => a u.i) :=
  v.move _ some (fun _ => rfl) (fun _ _ => rfl)

theorem Num.step (v : Num s a) (r : Rule s) : Num r.step (fun u => a u.i) :=
  v.move _ (fun k => some (some k)) (fun _ => rfl) (fun _ _ => rfl)

theorem Cheap.base (v : Cheap s a) (r : Rule s) : Cheap r.base (fun u => a u.i) :=
  v.restrict _ (fun _ => rfl)

theorem Cheap.step (v : Cheap s a) (r : Rule s) : Cheap r.step (fun u => a u.i) :=
  v.restrict _ (fun _ => rfl)

theorem Rule.short (r : Rule s) (v : Cheap s r.count) : Cheap r.step (fun u => u.j) :=
  (v.step r).weaken (fun u => u.lt.le)

theorem Rule.index (r : Rule s) (v : Cheap s r.count) : Num r.step (fun u => u.j) :=
  Num.read (s:=r.step) none (r.short v).width

theorem Rule.start (r : Rule s) (v : Cheap r.base (fun u => width u.x)) :
    Num r.base (fun u => u.x) := Num.read (s:=r.base) none v

theorem Rule.arg (r : Rule s) (v : Cheap r.step (fun u => width u.x)) :
    Num r.step (fun u => u.x) := Num.read (s:=r.step) (some none) v

theorem Rule.previous (r : Rule s) {x : Amount r.step}
    (v : Num r.step x) (e : ∀ u : r.step.Input, r.valid u.i u.j (x u)) :
    Gen r.step (fun u => r.value u.i u.j (x u)) := Gen.again v e

end SU8.Generator
