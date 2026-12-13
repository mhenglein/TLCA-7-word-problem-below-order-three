import FrontierResearch.Multiplicity

/-! Any successful comparison to a call would eventually have to
match the recursive letter itself. -/
namespace FrontierResearch.SpineBarrier
open Lambda Head Traces Multiplicity

def P (a : Shape) := closed (letter a)

/-- Zero or more arguments, with no restriction on the arguments. -/
inductive Call (a : Shape) : W → Prop where
  | root : Call a (.ap (P a) (P a))
  | arg : Call a f → Call a (.ap f x)

variable {a : Shape} {s t : W}

theorem Call.fresh (c : Call a t) : Call a (t.up 0) := by
  induction c with
  | root => exact .root
  | arg _ ih => exact .arg ih

theorem Call.move (c : Call a s) (m : Move s t) : Call a t := by
  induction c generalizing t with
  | root => exact ((Ready.partialTwo _ _).stuck m).elim
  | arg c ih =>
    cases m with
    | one => cases c
    | two => cases c with
      | root => exact .arg .root
      | arg c => cases c
    | left p => exact ih p |>.arg

theorem exclude (h : J s t) (ok : allowed 2 s) (c : Call a t) : False := by
  induction h with
  | var => cases c
  | split l _ ih _ =>
    cases c with
    | root => exact open_obstruction ok.1 a l
    | arg d => exact ih ok.1 d
  | first m _ ih => exact ih (Multiplicity.step m ok 0).1 c
  | second m _ ih => exact ih ok (c.move m)
  | @test s t _ _ ih =>
    exact ih ⟨(shift s 0 2).2.1 ok,trivial⟩ (.arg c.fresh)

theorem no_loop (w : Mix) (h : overTD w) (u : Shape) :
    ¬ Equal w (.app (letter u) (letter u)) :=
  fun e => exclude ((mixed_iff _ _).mp e) (permitted w h) (Call.root (a:=u))

theorem no_word (w : Mix) (h : overTD w) (t : Heights.Table) (n : Nat) :
    ¬ Equal w (ReductionOrbit.word t n) :=
  fun e => exclude ((mixed_iff _ _).mp e) (permitted w h)
    (.arg (.root (a:=GateCompiler.compile t)))

end FrontierResearch.SpineBarrier
