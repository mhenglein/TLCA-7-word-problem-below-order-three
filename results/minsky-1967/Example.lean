import FrontierResearch.Minsky

/-! From formal/, after building +FrontierResearch.Minsky:
    lake env lean ../results/minsky-1967/Example.lean
The proofs do not depend on the bounded executions at the end. -/
namespace FrontierResearch.Minsky.Example
open Machine ReductionSource

/-- State 0 moves right on blank and left on ink, preserving the cell.
State 1 moves left on blank and stops on ink. -/
def demo : TM 2 := ⟨0, #v[
  ⟨some ⟨1,true,false⟩,some ⟨1,false,true⟩⟩,
  ⟨some ⟨0,false,false⟩,none⟩]⟩

def blank : Tape := ⟨[],false,[]⟩
def inkRight : Tape := ⟨[],false,[true]⟩
def inkLeft : Tape := ⟨[true],true,[]⟩

theorem right :
    StopsAt demo.step (demo.start inkRight) ⟨1,⟨[false],true,[]⟩⟩ :=
  ⟨⟨1,.more rfl .nil⟩,rfl⟩

theorem left :
    StopsAt demo.step (demo.start inkLeft) ⟨1,⟨[],true,[true]⟩⟩ :=
  ⟨⟨1,.more rfl .nil⟩,rfl⟩

theorem computed :
    StopsAt (step (program demo)) ⟨0,5,0⟩ ⟨(program demo).length,2,0⟩ ∧
    StopsAt (step (program demo)) ⟨0,6,0⟩ ⟨(program demo).length,10,0⟩ :=
  ⟨(result demo inkRight _).mpr ⟨_,right,rfl⟩,(result demo inkLeft _).mpr ⟨_,left,rfl⟩⟩

/-- The first step crosses the end of the right list. The next two
windows repeat. Prove divergence without any fuel argument. -/
theorem loops : ¬ demo.Halts (demo.start blank) := by
  let s := demo.start blank
  let u : State 2 := ⟨1,⟨[false],false,[]⟩⟩
  let v : State 2 := ⟨0,⟨[],false,[false]⟩⟩
  have never {a z : State 2} {n} (r : Run demo.step a n z) :
      a = s ∨ a = u ∨ a = v → demo.step z ≠ none := by
    induction r with
    | nil => rintro (rfl|rfl|rfl) <;> intro h <;> cases h
    | more h _ ih =>
      rintro (rfl|rfl|rfl)
      · exact ih (.inr (.inl (Option.some.inj h.symm)))
      · exact ih (.inr (.inr (Option.some.inj h.symm)))
      · exact ih (.inr (.inl (Option.some.inj h.symm)))
  rintro ⟨z,⟨_,r⟩,e⟩
  exact never r (.inl rfl) e

theorem no_false_halt : ¬ Terminates (program demo) ⟨0,1,0⟩ :=
  fun h => loops ((halts demo blank).mp h)

theorem equality :
    Lambda.Equal (Fixed.W (program demo) (height demo inkRight))
      (Fixed.W (program demo) (Fixed.goal (program demo) 240)) :=
  (fixed demo inkRight).1.mpr ⟨_,right⟩

theorem inequality :
    ¬ Lambda.Equal (Fixed.W (program demo) (height demo blank))
      (Fixed.W (program demo) (height demo blank + 1)) :=
  fun h => loops ((fixed demo blank).2.2.mp h)

/-- A classical table that moves right once and enters the stop state. -/
def rightOnce : Table 0 := #v[
  (⟨1,true,false⟩,⟨1,true,true⟩), (⟨0,true,false⟩,⟨0,true,true⟩)]

theorem number :
    ∃ z, StopsAt (Book.step (Book.compile (program (classic rightOnce))))
      ⟨1,5^(2^3),0⟩ z ∧ Output z.a 2 := by
  apply (numerical rightOnce 3 2).mpr
  exact ⟨⟨1,⟨[false],false,[false,false,true]⟩⟩,⟨⟨1,.more rfl .nil⟩,rfl⟩,rfl,[],rfl⟩

/-- With x = 0 the machine stops on the only mark. No mark remains
to the right. This is a halt without a numerical result. -/
theorem no_number (y : Nat) : ¬ Value rightOnce 0 y := by
  let T := classic rightOnce
  have run : StopsAt T.step (T.start (delimited 0)) ⟨1,⟨[false],true,[]⟩⟩ :=
    ⟨⟨1,.more rfl .nil⟩,rfl⟩
  rintro ⟨u,h,_,l,e⟩
  rw [h.unique run] at e
  cases y <;> simp [List.replicate_succ] at e

/-- Count real instruction steps to a missing instruction or a positive
return to the given mark. A fuel cutoff is inconclusive. -/
def check (f : Config → Option Config) (start : Config) (fuel : Nat) :
    Option (String × Nat × Nat × Nat × Nat) := Id.run do
  let mut s := start
  for i in [0:fuel] do
    if i > 0 && s == start then return some ("return",i,s.pc,s.a,s.b)
    match f s with
    | none => return some ("halt",i,s.pc,s.a,s.b)
    | some v => s := v
  return none

#eval (program demo).length
#eval check (step (program demo)) (input inkRight) 100000
#eval check (step (program demo)) (input inkLeft) 100000
#eval check (step (program demo)) (boundary demo (demo.start blank)) 100000
#eval check (Book.step (Book.compile (program demo))) ⟨1,5,0⟩ 100000
#eval check (Book.step (Book.compile (program demo)))
  (Book.place (program demo) (boundary demo (demo.start blank))) 100000

#eval check (step (Drain.clean (program demo))) (input inkRight) 100000
#eval check (step (program (classic rightOnce))) (input (delimited 1)) 100000

end FrontierResearch.Minsky.Example
