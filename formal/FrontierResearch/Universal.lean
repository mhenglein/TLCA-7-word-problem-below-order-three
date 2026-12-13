import FrontierResearch.Interpreter
import FrontierResearch.Assembler

/-! A single finite source program. Only the marked configuration varies. -/
namespace FrontierResearch.Universal
open Machine ReductionSource Virtual Registers Frame Block Assembler Interpreter

def loop : Cmd := .loop 4 body
def program : List Instr := compile loop

def startAt (i : Nat) (xs : List Instr) (s : Config) :=
  mark i (state xs s 1)

theorem consume (xs : List Instr) (s : Config) :
    put (state xs s 1) 4 (state xs s 1 4 - 1) = state xs s 0 := by
  unfold state
  rw [write4]
  rfl

/-- A copy of the loop may start after any initialization code. -/
theorem at_loop {p : List Instr} {i : Nat}
    (h : At p i (emit loop i p.length)) (xs : List Instr) (s : Config) :
    Terminates p (startAt i xs s) ↔ Terminates xs s := by
  apply Emulate.iff_of_paths _ _ (startAt i xs)
  · intro v e
    have a := body_ok xs v
    rw [e] at a
    have ev : Eval loop (state xs v 1) (state xs v 0) :=
      .more (Nat.zero_lt_succ _) (by rw [consume]; exact a) (.stop rfl)
    apply Emulate.back (Assembler.run ev h)
    exact .done (by simp [mark, step])
  · intro v u e
    have a := body_ok xs v
    rw [e] at a
    apply again h (Nat.zero_lt_succ _)
    rw [consume]
    exact a

theorem universal (xs : List Instr) (s : Config) :
    Terminates program (startAt 0 xs s) ↔ Terminates xs s := by
  apply at_loop
  unfold program compile
  rw [Assembler.length]
  exact whole _

def prepend (c : Cmd) := compile (.seq c loop)

theorem initialized {c : Cmd} {z : Store} {xs : List Instr} {s : Config}
    (ev : Eval c z (state xs s 1)) :
    Terminates (prepend c) (mark 0 z) ↔ Terminates xs s := by
  let p := prepend c
  have h : At p 0 (emit (.seq c loop) 0 p.length) := by
    unfold p prepend compile
    rw [Assembler.length]
    exact whole _
  rw [emit] at h
  have path := Assembler.run ev (Block.left h)
  rw [← at_loop (restCmd h) xs s]
  exact ⟨fun a => by
    obtain ⟨_,l⟩ := Emulate.count a
    obtain ⟨_,_,t⟩ := Emulate.decrease path l
    exact Emulate.terminates t, Emulate.back path⟩

theorem yes : Terminates program (startAt 0 [] ⟨0,0,0⟩) :=
  (universal _ _).mpr (.done rfl)

theorem no : ¬ Terminates program (startAt 0 [.incA, .decA 0] ⟨0,0,0⟩) :=
  fun h => looping_example ((universal _ _).mp h)

end FrontierResearch.Universal
