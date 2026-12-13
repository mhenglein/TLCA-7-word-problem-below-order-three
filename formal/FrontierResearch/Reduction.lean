import FrontierResearch.ReductionOrbit
import FrontierResearch.ReductionSource

/-! A many-one reduction. The source is Problem 5 of Dudenhefner (2022).
The target is unrestricted beta-eta conversion of the closed translations.
The external undecidability theorem is not an axiom in this development. -/
namespace FrontierResearch.Reduction
open Lambda Machine ReductionOrbit

/-- The program determines the tree and hence the threshold. Only the two
initial heights depend on the starting configuration. -/
def reduce (p : List Instr) (s : Config) : Mix × Mix :=
  let t := table p
  let n := start p s (GateCompiler.limit t)
  (word t n, word t (n+1))

theorem letters (p : List Instr) (s : Config) :
    alphabet (table p) (reduce p s).1 ∧ alphabet (table p) (reduce p s).2 :=
  ⟨word_letters _ _, word_letters _ _⟩

/-- No input bound, promise on the program or restriction on the conversion. -/
theorem reduction_iff (p : List Instr) (s : Config) :
    Equal (reduce p s).1 (reduce p s).2 ↔ ReductionSource.Terminates p s := by
  let cap := GateCompiler.limit (table p)
  let n := start p s cap
  have left : ∀ i, cap ≤ (table p).orbit n i := high p s cap false
  have right : ∀ j, cap ≤ (table p).orbit (n+1) j := high p s cap true
  exact (orbit_iff left right).trans ((meets_iff p s cap).trans (ReductionSource.halts_iff p s))

/-- Run a proposed decision algorithm on just the computed pair. -/
def pullback (test : Mix → Mix → Bool) (p : List Instr) (s : Config) : Bool :=
  let input := reduce p s
  test input.1 input.2

theorem pullback_iff (test : Mix → Mix → Bool)
    (ok : ∀ u v, test u v = true ↔ Equal u v) (p : List Instr) (s : Config) :
    pullback test p s = true ↔ ReductionSource.Terminates p s :=
  (ok _ _).trans (reduction_iff p s)

theorem yes :
    let input := reduce [.decA 0] ⟨0,1,0⟩
    Equal input.1 input.2 :=
  (reduction_iff [.decA 0] ⟨0,1,0⟩).mpr ReductionSource.halting_example

theorem no :
    let input := reduce [.incA, .decA 0] ⟨0,0,0⟩
    ¬ Equal input.1 input.2 :=
  fun e => ReductionSource.looping_example ((reduction_iff [.incA, .decA 0] ⟨0,0,0⟩).mp e)

end FrontierResearch.Reduction
