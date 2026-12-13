import FrontierResearch.Registers

/-! A small imperative language over a fixed bank of ten counters. -/
namespace FrontierResearch.Virtual
open Registers

inductive Cmd where
  | skip
  | add (r : Reg)
  | seq (c d : Cmd)
  | test (r : Reg) (zero pos : Cmd)
  | loop (r : Reg) (body : Cmd)

/-- Both branching operations decrement on success. An evaluation is finite. -/
inductive Eval : Cmd → Store → Store → Prop where
  | skip : Eval .skip s s
  | add : Eval (.add r) s (put s r (s r + 1))
  | seq : Eval c s t → Eval d t u → Eval (.seq c d) s u
  | zero : s r = 0 → Eval c s t → Eval (.test r c d) s t
  | pos : 0 < s r → Eval d (put s r (s r - 1)) t → Eval (.test r c d) s t
  | stop : s r = 0 → Eval (.loop r c) s s
  | more : 0 < s r → Eval c (put s r (s r - 1)) t →
      Eval (.loop r c) t u → Eval (.loop r c) s u

end FrontierResearch.Virtual
