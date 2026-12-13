import FrontierResearch.Minsky.Behavior
import FrontierResearch.Minsky.Words
import FrontierResearch.CeerUniversal

/-! The compiler and step proofs are in Minsky.Simulation. Behavior
gives the book's numerical convention. Words connects to Compact.fixed.
This last consequence uses the repository's separate graph construction. -/
namespace FrontierResearch.Minsky

/-- One reduction for each equivalence relation with a supplied Turing
recognizer of its paired graph. No enumeration of recognizers is assumed. -/
theorem graph {k : Nat} (T : TM k) (R : Nat → Nat → Prop) (h : Equivalence R)
    (recognizes : ∀ n, Ceer.graph R n ↔ T.Halts (T.start (unary n))) :
    ∃ g, Hardness.Computes g ∧ ∀ x y, R x y ↔ CeerUniversal.eqn (g x) (g y) :=
  CeerUniversal.reduce R h
    ⟨recognizer T,fun n => (recognizes n).trans (unary_iff T n).symm⟩

end FrontierResearch.Minsky
