import FrontierResearch.ReductionSource

/-! Relocatable CM2 fragments. Each exit is an actual address in the surrounding
program. Pos records a nonempty path, including a possible return to its start. -/
namespace FrontierResearch.Block
open Machine ReductionSource

def At (p : List Instr) (i : Nat) (code : List Instr) : Prop :=
  ∀ j x, code[j]? = some x → p[i+j]? = some x

inductive Pos (p : List Instr) : Config → Config → Prop where
  | single {s t} : step p s = some t → Pos p s t
  | trans {s t u} : Pos p s t → Pos p t u → Pos p s u

structure Op where
  size : Nat
  emit : Nat → Nat → Nat → List Instr
  length : ∀ i z nz, (emit i z nz).length = size

variable {p a b : List Instr} {i : Nat}

theorem whole (p : List Instr) : At p 0 p := by
  intro j x h
  simpa using h

theorem left (h : At p i (a ++ b)) : At p i a := by
  intro j x e
  apply h
  have lt : j < a.length := by
    by_cases l : j < a.length
    · exact l
    rw [List.getElem?_eq_none (Nat.le_of_not_gt l)] at e
    cases e
  rw [List.getElem?_append_left lt, e]

theorem right (h : At p i (a ++ b)) : At p (i + a.length) b := by
  intro j x e
  rw [Nat.add_assoc]
  apply h
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, e]

theorem head {x : Instr} (h : At p i (x :: a)) : p[i]? = some x := h 0 _ rfl

theorem tail {x : Instr} (h : At p i (x :: a)) : At p (i+1) a := by
  simpa using right (a := [x]) (b := a) h

end FrontierResearch.Block
