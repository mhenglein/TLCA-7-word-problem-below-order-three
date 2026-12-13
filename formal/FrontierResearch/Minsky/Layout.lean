import FrontierResearch.Assembler
import FrontierResearch.Minsky.Binary
import FrontierResearch.Minsky.Encoding

/-! One two-way dispatch and two command bodies per Turing state.
The first pass computes addresses without following the control graph. -/
namespace FrontierResearch.Minsky
open Machine Assembler Virtual Registers Block

variable {k : Nat}

/-- Dispatch has consumed the scanned bit. On a missing instruction
put that bit back, so the final counters still describe the tape. -/
def arm (b : Bool) : Option (Action k) → Cmd
  | none => if b then .add 0 else .skip
  | some a => Binary.shift a.right a.write

def width (r : Row k) : Nat :=
  (down 0).size + (size (arm false r.blank) + size (arm true r.ink))

def offset : List (Row k) → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | r :: rs, i+1 => width r + offset rs i

def dest (addr : Fin k → Nat) (exit : Nat) : Option (Action k) → Nat
  | none => exit
  | some a => addr a.next

def block (addr : Fin k → Nat) (exit i : Nat) (r : Row k) : List Instr :=
  let j := i + (down 0).size
  let l := j + size (arm false r.blank)
  (down 0).emit i j l ++
    (emit (arm false r.blank) j (dest addr exit r.blank) ++
     emit (arm true r.ink) l (dest addr exit r.ink))

def rows (addr : Fin k → Nat) (exit : Nat) : Nat → List (Row k) → List Instr
  | _, [] => []
  | i, r :: rs => block addr exit i r ++ rows addr exit (i + width r) rs

theorem block_length (a : Fin k → Nat) (e i : Nat) (r : Row k) :
    (block a e i r).length = width r := by
  simp only [block,width,List.length_append,Op.length,Assembler.length]

theorem rows_length (a : Fin k → Nat) (e i : Nat) (rs : List (Row k)) :
    (rows a e i rs).length = offset rs rs.length := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [rows,List.length_append,block_length,ih,List.length_cons,offset]

theorem locate {p : List Instr} {a : Fin k → Nat} {e i j : Nat} {rs : List (Row k)}
    {r : Row k} (h : At p i (rows a e i rs)) (get : rs[j]? = some r) :
    At p (i + offset rs j) (block a e (i + offset rs j) r) := by
  induction rs generalizing i j with
  | nil => simp at get
  | cons x xs ih =>
    rw [rows] at h
    cases j with
    | zero =>
      cases Option.some.inj get
      exact Block.left h
    | succ j =>
      have tail := Block.right h
      rw [block_length] at tail
      rw [offset,← Nat.add_assoc]
      exact ih (j:=j) tail get

/-- c prepares the input. Even the identity command jumps to the initial
state, so the entry address of the entire program is always zero. -/
def address (T : TM k) (c : Cmd) (q : Fin k) :=
  size c + offset T.rows.toList q.val

def endPC (T : TM k) (c : Cmd) :=
  size c + offset T.rows.toList T.rows.toList.length

def build (T : TM k) (c : Cmd) :=
  emit c 0 (address T c T.initial) ++
    rows (address T c) (endPC T c) (size c) T.rows.toList

theorem build_length (T : TM k) (c : Cmd) : (build T c).length = endPC T c := by
  rw [build,List.length_append,Assembler.length,rows_length]
  rfl

theorem at_state (T : TM k) (c : Cmd) (q : Fin k) :
    At (build T c) (address T c q)
      (block (address T c) (build T c).length (address T c q) (T.row q)) := by
  have h := Block.whole (build T c)
  unfold build at h
  have a := Block.right h
  rw [Assembler.length,Nat.zero_add] at a
  rw [build_length]
  apply locate a
  rw [List.getElem?_eq_getElem (by simp),Vector.getElem_toList]
  rfl

theorem offset_lt (rs : List (Row k)) {i j : Nat} (h : i < j) (b : j ≤ rs.length) :
    offset rs i < offset rs j := by
  induction rs generalizing i j with
  | nil => simp at b; omega
  | cons r rs ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        rw [offset,offset,width]
        have : 0 < (down 0).size := by decide
        omega
      | succ i =>
        rw [offset,offset]
        have := ih (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le_succ b)
        omega

theorem address_lt (T : TM k) (c : Cmd) (q : Fin k) :
    address T c q < (build T c).length := by
  rw [address,build_length,endPC]
  have := offset_lt T.rows.toList (i:=q.val) (by simp) (Nat.le_refl _)
  omega

theorem address_injective (T : TM k) (c : Cmd) {q r : Fin k}
    (h : address T c q = address T c r) : q = r := by
  unfold address at h
  have lt (x y : Fin k) (l : x.val < y.val) :=
    offset_lt T.rows.toList l (by simp)
  apply Fin.ext
  by_cases v : q.val < r.val
  · have := lt q r v
    omega
  by_cases w : r.val < q.val
  · have := lt r q w
    omega
  omega

end FrontierResearch.Minsky
