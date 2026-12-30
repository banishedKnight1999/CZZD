import SU8.RAMLeader

/-! The sign is consumed once. The magnitude goes to exactly one of the two
numerator slots. The third slot stores the denominator. -/
namespace SU8.RAM
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000

variable {p₀ q₀ : Cmd} {a b c d : Data} {Γ : List Cmd} {m n k j p : ℕ}

open Cmd SU8.Generator
variable {s t : List Data} {w v : Word} {i o : Bool} {x y : ℕ}

open Board (Bus UnitOp Sheet cut)
open Serial (bits bits_length)
variable {f g : Bus} {B L N : ℕ}

open WireFormat (binary binary_length leader leader_length)
open Serial (packNat packQ qlength pack_length)
def parseNumber := seq parseNat (pair (seq left trim) right)

theorem parseNumber_exec (x : ℕ) (v : Word) :
    Exec Γ parseNumber (string (packNat x ++ v))
      (.node (number x) (string v)) (80*width x+40) := by
  have e := trim_exec (Γ:=Γ) (bits (width x) x)
  rw [bits_length] at e
  exact ((parseNat_exec _ _).seq (e.toLeft.pair Exec.snd)).pad (by omega)

def separate := branch left (pair nil (seq right left)) (pair (seq right left) nil)
def signedInput (q : ℚ) (v : Word) :=
  Data.node (digit (decide (q.num < 0))) (.node (number q.num.natAbs) (string v))

theorem separate_exec (q : ℚ) (v : Word) :
    Exec Γ separate (signedInput q v)
      (.node (number q.num.toNat) (number (-q.num).toNat)) 7 := by
  unfold signedInput separate
  by_cases h : q.num < 0
  · rw [decide_eq_true h,show q.num.toNat = 0 by omega,
      show (-q.num).toNat = q.num.natAbs by omega,number_zero]
    exact Exec.fst.yes (Exec.nil.pair Exec.snd.first)
  rw [decide_eq_false h,show q.num.toNat = q.num.natAbs by omega,
    show (-q.num).toNat = 0 by omega,number_zero]
  exact Exec.fst.no (Exec.snd.first.pair Exec.nil)

def triple (q : ℚ) := [q.num.toNat,(-q.num).toNat,q.den]
def three (q : ℚ) (a : Data) :=
  Data.node (number q.num.toNat) (.node (number (-q.num).toNat) (.node (number q.den) a))

def parseOne := seq (pair left (seq right parseNumber)) (seq
  (pair separate (seq (seq right right) parseNumber))
  (pair (seq left left) (pair (seq left right) right)))

theorem parseOne_exec (q : ℚ) (v : Word) :
    Exec Γ parseOne (string (packQ q ++ v)) (three q (string v)) (60*(packQ q).length) := by
  have e : Exec Γ (pair left (seq right parseNumber)) (string (packQ q ++ v))
      (signedInput q (packNat q.den ++ v)) (80*width q.num.natAbs+44) := by
    rw [packQ,List.cons_append,List.append_assoc]
    exact (Exec.fst.pair (Exec.snd.seq (parseNumber_exec q.num.natAbs _))).pad (by omega)
  have t := (separate_exec (Γ:=Γ) q (packNat q.den ++ v)).pair
    (Exec.snd.second.seq (parseNumber_exec q.den v))
  exact (e.seq (t.seq (Exec.fst.first.pair (Exec.fst.second.pair Exec.snd)))).pad
    (by rw [qlength];omega)

def stepQ := pair left (pair (seq right left)
  (pair (seq (seq right right) left) (seq (seq (seq right right) right) call)))

def streamBody := branch src (seq parseOne stepQ) nil
def parseAll := recur streamBody

def raw (s : List ℚ) := s.flatMap packQ
def parts (s : List ℚ) := s.flatMap triple
def linked (s : List ℕ) := linear (s.map number)

theorem parseAll_exec (s : List ℚ) :
    Exec Γ parseAll (string (raw s)) (linked (parts s)) (80*(raw s).length+4) := by
  induction s with
  | nil => exact (Exec.src.no Exec.nil).recur.pad (by decide)
  | cons q s ih =>
    have t : Exec (streamBody::Γ) stepQ (three q (string (raw s))) (three q (linked (parts s)))
        (80*(raw s).length+25) := by
      exact (Exec.fst.pair (Exec.snd.first.pair
        (Exec.snd.second.first.pair (Exec.snd.second.second.seq ih.call)))).pad (by omega)
    change Exec Γ parseAll (string (packQ q ++ raw s)) _ (80*(packQ q ++ raw s).length+4)
    change Exec Γ parseAll _ (three q (linked (parts s))) _
    have a := parseOne_exec (Γ:=streamBody::Γ) q (raw s)
    rw [List.length_append]
    refine (Exec.src.yes (a.seq t)).recur.pad ?_
    rw [qlength];omega

theorem parts_length (s : List ℚ) : (parts s).length = 3*s.length := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    change (triple q ++ parts s).length = _
    rw [List.length_append,ih,List.length_cons]
    rw [show (triple q).length = 3 from rfl];omega

end SU8.RAM
