import SU8.FieldAccess

/-! Random access to signed blocks agrees with the streaming decoder. Re-encoding
checks all 63 fields in order. -/
open SU8.Encoding
namespace SU8.WireFormat
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {p : ℕ}
def flat {p n : ℕ} (f : Fin n → Digit p) := (List.ofFn (fun i => fieldBits (f i))).flatten

theorem flat_eq {p n : ℕ} (f : Fin n → Digit p) : flat f = sequence f := by
  unfold flat
  induction n with
  | zero => simp [sequence]
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,sequence]
    exact congrArg (fieldBits (f 0) ++ ·) (ih (fun i => f i.succ))

def fieldAt (p : ℕ) (a : List Bool) (i : ℕ) :=
  signed p (unsigned ((a.drop (i*(p+9))).take (p+9)))

theorem scan_eq (p n : ℕ) (a : List Bool) :
    scan p n a = (fun i : Fin n => fieldAt p a i.val,a.drop (n*(p+9))) := by
  induction n generalizing a with
  | zero =>
    refine Prod.ext ?_ (by simp [scan])
    funext i;exact Fin.elim0 i
  | succ n ih =>
    rw [scan,ih]
    refine Prod.ext ?_ ?_
    · funext i
      cases i using Fin.cases with
      | zero => simp [fieldAt]
      | succ j =>
        simp only [Fin.cons_succ,Fin.val_succ,fieldAt,List.drop_drop,Nat.succ_mul]
        rw [add_comm (p+9)]
    simp only [List.drop_drop,Nat.succ_mul]
    rw [add_comm (p+9)]

def serialize (w : Code p) := leader p ++ (w.1 :: flat (packedFields w.2))

theorem serialize_eq (w : Code p) : serialize w = write w := by rw [serialize,packedFields_eq,flat_eq];rfl

def parse (a : List Bool) : Option Message :=
  let (p,t) := parseLeader a
  match t with
  | [] => none
  | s :: x => restore p s (fun i => fieldAt p x i.val)

theorem parse_eq (a : List Bool) : parse a = (read a).1 := by
  rw [parse,read]
  rcases parseLeader a with ⟨p,_|⟨s,t⟩⟩
  · rfl
  simp only [scan_eq]

end SU8.WireFormat
