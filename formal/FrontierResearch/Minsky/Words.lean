import FrontierResearch.Minsky.Simulation
import FrontierResearch.Hardness

/-! Applications to the exact partial machine semantics of TLCA 7.
The one-interpreter corollary is downstream of the simulation. -/
namespace FrontierResearch.Minsky
open Machine ReductionSource

variable {k : Nat}

theorem cleanup (T : TM k) (t : Tape) :
    let p := program T
    let s := normalize p (input t)
    (Terminates (Drain.clean p) s ↔ T.Halts (T.start t)) ∧
    (T.Halts (T.start t) → ∃ i, run (Drain.clean p) s i = Drain.finish p) :=
  ⟨(Drain.clean_iff _ _).trans (halts T t),fun h => Drain.reaches ((halts T t).mpr h)⟩

def height (T : TM k) (t : Tape) := Fixed.input (program T) 240 (input t)

/-- Both choices of the right word use the same input height. -/
theorem fixed (T : TM k) (t : Tape) :
    let W := Fixed.W (program T)
    let n := height T t
    let z := Fixed.goal (program T) 240
    (Lambda.Equal (W n) (W z) ↔ T.Halts (T.start t)) ∧
    (WeakOpen.Path (Head.closed (W n)) (Head.closed (W z)) ↔ T.Halts (T.start t)) ∧
    (Lambda.Equal (W n) (W (n+1)) ↔ T.Halts (T.start t)) := by
  have a := Compact.fixed (program T) (input t)
  have e := halts T t
  exact ⟨a.1.trans e,a.2.1.trans e,a.2.2.trans e⟩

def sharedHeight (T : TM k) (t : Tape) :=
  Fixed.input Universal.program 240 (Universal.startAt 0 (program T) (input t))

/-- Here even the table and target are independent of the Turing machine. -/
theorem shared (T : TM k) (t : Tape) :
    let W := Fixed.W Universal.program
    let n := sharedHeight T t
    let z := Fixed.goal Universal.program 240
    (Lambda.Equal (W n) (W z) ↔ T.Halts (T.start t)) ∧
    (WeakOpen.Path (Head.closed (W n)) (Head.closed (W z)) ↔ T.Halts (T.start t)) ∧
    (Lambda.Equal (W n) (W (n+1)) ↔ T.Halts (T.start t)) := by
  have a := Compact.fixed Universal.program (Universal.startAt 0 (program T) (input t))
  have e := (Universal.universal (program T) (input t)).trans (halts T t)
  exact ⟨a.1.trans e,a.2.1.trans e,a.2.2.trans e⟩

/-- Input (2^x,0) as in Hardness. The initializer runs in this program. -/
def recognizer (T : TM k) := build T Binary.prepare

theorem from_power (T : TM k) {c : Virtual.Cmd} {t : Tape} {x : Nat}
    (a : Virtual.Eval c (PreludeCode.single x) (bank t)) :
    Terminates (build T c) (Hardness.unary x) ↔ T.Halts (T.start t) := by
  have e : Hardness.unary x = Assembler.mark 0 (PreludeCode.single x) := by
    rw [Assembler.mark,Hardness.packed]
    rfl
  rw [e,terminates_iff]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨u,d,_⟩ := (initialized T a z).mp h
    exact ⟨u,d⟩
  · rintro ⟨u,h⟩
    exact ⟨_,(initialized T a _).mpr ⟨u,h,rfl⟩⟩

theorem unary_iff (T : TM k) (x : Nat) :
    Terminates (recognizer T) (Hardness.unary x) ↔ T.Halts (T.start (unary x)) := by
  apply from_power
  rw [bank,bits_unary]
  exact Binary.prepare_ok x

theorem delimited_iff (T : TM k) (x : Nat) :
    Terminates (build T Binary.delimiter) (Hardness.unary x) ↔
      T.Halts (T.start (delimited x)) := by
  apply from_power
  rw [bank,bits_delimited]
  exact Binary.delimiter_ok x

theorem recognized (T : TM k) :
    Hardness.Recognized (fun x => T.Halts (T.start (unary x))) :=
  ⟨recognizer T,fun x => (unary_iff T x).symm⟩

/-- The reductions on numerical input have a program in CM2 itself. -/
theorem tests (T : TM k) :
    let f := Hardness.index (recognizer T)
    Hardness.Computes f ∧ ∀ x,
      (Hardness.target (f x) ↔ T.Halts (T.start (unary x))) ∧
      (Hardness.forward (f x) ↔ T.Halts (T.start (unary x))) ∧
      (Hardness.adjacent (f x) ↔ T.Halts (T.start (unary x))) := by
  refine ⟨Hardness.index_computable _,fun x => ?_⟩
  have h := Hardness.tests (recognizer T) x
  have u := unary_iff T x
  exact ⟨h.1.trans u,h.2.1.trans u,h.2.2.trans u⟩

end FrontierResearch.Minsky
