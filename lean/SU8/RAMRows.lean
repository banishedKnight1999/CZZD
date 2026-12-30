import SU8.RAMRational
import SU8.InputRows

/-! A list of binary integers becomes a persistent bus. Empty slots continue to read
as zero. The 386 input positions use the same order as the register program. -/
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
open IndexBits (code)
open Reply (Input)
open Serial (entries packet)

def indexed (s : List ℕ) := s.map (fun i => row (code i))
def look (s : List ℕ) (j : ℕ) := s[j]?.getD 0

def Small (B : ℕ) (s : List ℕ) := ∀ j, width (look s j) ≤ B

theorem Small.bound {s : List ℕ} (u : Small B s) {x : ℕ} (hx : x ∈ s) :
    width x ≤ B := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hx
  have e := u i
  rw [look,h,Option.getD_some] at e
  exact e

theorem Small.record {s : List ℕ} (u : Small B s) :
    Stored B s.length (vector (indexed s)) (look s) := by
  refine ⟨_,by simp [indexed],rfl,?_⟩
  intro j
  have h := u j
  unfold look at h ⊢
  rw [slot,indexed,List.getElem?_map]
  cases e : s[j]? with
  | none => exact Shows.zero
  | some x =>
    rw [e] at h
    exact ⟨code x,(code_short _).trans h,code_read x,rfl⟩

def ceiling (B : ℕ) := allot B (B+1)

theorem ceiling_pos (B : ℕ) : B+1 ≤ ceiling B := allot_min _ _
theorem ceiling_width (B : ℕ) : width B ≤ ceiling B := allot_base _ _

def turnBody := branch src (pair (seq left beginVector) (seq right call)) nil
def turnRows := recur turnBody

theorem turnRows_exec (s : List ℕ) (b : Small B s) :
    Exec Γ turnRows (linked s) (linear (indexed s)) ((1200*ceiling B)*s.length+4) := by
  induction s with
  | nil => exact (Exec.src.no Exec.nil).recur.pad (by omega)
  | cons x s ih =>
    have h := (code_short x).trans (b.bound List.mem_cons_self)
    have u := row_short (Γ:=turnBody::Γ) (code x) h
    have t := ih (fun j => b (j+1))
    refine (Exec.src.yes (u.toLeft.pair t.call.toRight)).recur.pad ?_
    have : allot B ((code x).length+1) ≤ ceiling B := allot_mono (by omega)
    have := ceiling_pos B
    rw [List.length_cons,Nat.mul_succ]
    omega

def storeRows := seq turnRows beginVector

theorem storeRows_exec (s : List ℕ) (b : Small B s) (h : s.length ≤ B) (l : s.length ≤ 386) :
    Exec Γ storeRows (linked s) (vector (indexed s)) (470000*ceiling B) := by
  have t := build_exec (Γ:=Γ) (indexed s)
  rw [show (indexed s).length = s.length by simp [indexed]] at t
  refine ((turnRows_exec s b).seq t).pad ?_
  have c := Nat.mul_le_mul_left (1200*ceiling B) l
  rw [mul_comm _ 386] at c
  have w := Nat.mul_le_mul_right s.length (width_mono h)
  have i := Nat.mul_le_mul_left (width B) h
  have d := ceiling_pos B
  simp only [ceiling,allot,mul_add,mul_one,add_mul,mul_assoc,one_mul] at *
  omega

def values (p : ℕ) (R : Input) := (packet R).length::p::parts (entries R)

theorem values_length (p : ℕ) (R : Input) : (values p R).length = 386 := by
  simp only [values,List.length_cons,parts_length,entries,List.length_ofFn]

end SU8.RAM
