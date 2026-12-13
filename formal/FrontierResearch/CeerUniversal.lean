import FrontierResearch.Combined

/-! One fixed three-letter sequence. The input map for an equivalence
relation takes one number, and is total in the same two-counter model. -/
namespace FrontierResearch.CeerUniversal
open Machine ReductionSource Hardness UniversalOrbit Combined
open Ceer Numbering PreludeCode

def UniversalGraph (E : Nat → Nat → Prop) : Prop :=
  Equivalence E ∧ Recognized (graph E) ∧
    ∀ R, Equivalence R → Recognized (graph R) →
      ∃ g, Computes g ∧ ∀ x y, R x y ↔ E (g x) (g y)

def eqn (x y : Nat) := Lambda.Equal (W machine x) (W machine y)

theorem equivalence : Equivalence eqn := by
  have e (x y) := Traces.mixed_iff (W machine x) (W machine y)
  exact ⟨fun x => (e x x).mpr (Traces.same _),
    fun {x y} h => (e y x).mpr (Traces.flip ((e x y).mp h)),
    fun {x y z} a b => (e x z).mpr (Traces.chain ((e x y).mp a) ((e y z).mp b))⟩

theorem single_input (u q : List Instr) :
    Computes (fun x => choose u q (pair 0 x)) := by
  apply arithmetic (c:=.seq (scale0 2) (fixed (UniversalOrbit.scale u) (Interpreter.code q)))
  intro x
  have e : pair 0 x = x*2 := by simp [pair,Decoder.cell,Nat.mul_comm]
  rw [e]
  exact .seq (scale0_ok _) (fixed_ok _ _ _)

theorem reduce (R : Nat → Nat → Prop) (h : Equivalence R) (r : Recognized (graph R)) :
    ∃ g, Computes g ∧ ∀ x y, R x y ↔ eqn (g x) (g y) := by
  obtain ⟨p,hp⟩ := r
  obtain ⟨q,hq⟩ := CeerCode.computable p
  have pos : 0 < machine.length := by simp [machine,FirstReturn.program]
  have v := extends_run (realizes (f:=advance p) hq) pos (tail machine)
  refine ⟨fun x => choose (Drain.clean (joint machine)) q (pair 0 x),single_input _ q,?_⟩
  intro x y
  exact (Ceer.meeting h hp x y).trans (embed v _ _).symm

theorem universal : UniversalGraph eqn :=
  ⟨equivalence,Raw.paired _,reduce⟩

/-- The same table and the same sequence witness all four assertions. -/
theorem together :
    (∀ n, ReductionOrbit.alphabet (table (Drain.clean (joint machine))) (W machine n)) ∧
    UniversalGraph eqn ∧ Packed.Complete (Combined.target machine) ∧
    Packed.Complete (Combined.forward machine) ∧ Packed.Complete (Combined.adjacent machine) :=
  ⟨Fixed.letters _,universal,all_tests _⟩

end FrontierResearch.CeerUniversal
