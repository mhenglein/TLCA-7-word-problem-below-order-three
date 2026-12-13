import FrontierResearch.Virtual
import FrontierResearch.Factors
import FrontierResearch.Emulate

/-! Every command gets an entry and a continuation. A true loop test decrements
the guard and enters the body. The body's continuation is the test itself. -/
namespace FrontierResearch.Assembler
open Registers Virtual Machine ReductionSource Block

def up (r : Reg) := Factors.mul (prime r)
def down (r : Reg) := Factors.divide (prime r)

def size : Cmd → Nat
  | .skip => 2
  | .add r => (up r).size
  | .seq c d => size c + size d
  | .test r c d => (down r).size + (size c + size d)
  | .loop r c => (down r).size + size c

def emit : Cmd → Nat → Nat → List Instr
  | .skip, _, e => [.incA, .decA e]
  | .add r, i, e => (up r).emit i e e
  | .seq c d, i, e => emit c i (i+size c) ++ emit d (i+size c) e
  | .test r c d, i, e =>
    let j := i+(down r).size
    (down r).emit i j (j+size c) ++ (emit c j e ++ emit d (j+size c) e)
  | .loop r c, i, e =>
    let j := i+(down r).size
    (down r).emit i e j ++ emit c j i

theorem length (c : Cmd) (i e : Nat) : (emit c i e).length = size c := by
  induction c generalizing i e <;> simp_all only [emit, size, List.length_append,
    Op.length, List.length_cons, List.length_nil]

def mark (i : Nat) (s : Store) : Config := ⟨i, pack s, 0⟩

variable {p : List Instr} {i j e : Nat} {c d : Cmd} {s t : Store} {r : Reg}

theorem restOp {op : Op} {code : List Instr} (h : At p i (op.emit i j e ++ code)) :
    At p (i+op.size) code := by
  simpa only [op.length] using Block.right h

theorem restCmd {code : List Instr} (h : At p i (emit c i j ++ code)) :
    At p (i+size c) code := by
  simpa only [length] using Block.right h

theorem skip (h : At p i (emit .skip i e)) : Pos p (mark i s) (mark e s) := by
  change At p i [.incA, .decA e] at h
  exact Pos.trans (t := ⟨i+1,pack s+1,0⟩)
    (.single (by simp [mark, step, Block.head h]))
    (.single (by simp [mark, step, Block.head (Block.tail h)]))

theorem add (h : At p i (emit (.add r) i e)) :
    Pos p (mark i s) (mark e (put s r (s r+1))) := by
  unfold mark
  rw [inc]
  exact Factors.mul_ok (z:=e) (prime_pos r) h

theorem miss (h : At p i ((down r).emit i j e)) (v : s r = 0) :
    Pos p (mark i s) (mark j s) :=
  Factors.div_no (nz:=e) (prime_pos r) h (Registers.zero v)

theorem hit (h : At p i ((down r).emit i j e)) (v : 0 < s r) :
    Pos p (mark i s) (mark e (put s r (s r-1))) := by
  obtain ⟨yes,eq⟩ := decr v
  unfold mark
  rw [← eq]
  exact Factors.div_yes (z:=j) (prime_pos r) h yes

theorem run (a : Eval c s t) (h : At p i (emit c i e)) :
    Pos p (mark i s) (mark e t) := by
  induction a generalizing i e with
  | skip => exact skip h
  | add => exact add h
  | seq _ _ l r =>
    rw [emit] at h
    exact (l (Block.left h)).trans (r (restCmd h))
  | zero v _ ih =>
    rw [emit] at h
    exact (miss (Block.left h) v).trans (ih (Block.left (restOp h)))
  | pos v _ ih =>
    rw [emit] at h
    exact (hit (Block.left h) v).trans (ih (restCmd (restOp h)))
  | stop v =>
    rw [emit] at h
    exact miss (Block.left h) v
  | more v _ _ l r =>
    have k := r h
    rw [emit] at h
    exact (hit (Block.left h) v).trans ((l (restOp h)).trans k)

/-- One iteration can return even when the entire loop has no evaluation. -/
theorem again (h : At p i (emit (.loop r c) i e)) (v : 0 < s r)
    (a : Eval c (put s r (s r - 1)) t) : Pos p (mark i s) (mark i t) := by
  rw [emit] at h
  exact (hit (Block.left h) v).trans (run a (restOp h))

def compile (c : Cmd) := emit c 0 (size c)

theorem compiled (a : Eval c s t) :
    Pos (compile c) (mark 0 s) (mark (compile c).length t) := by
  unfold compile
  rw [length]
  exact run a (whole _)

end FrontierResearch.Assembler
