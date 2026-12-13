# Checking the repeated argument comparison

13 December 2026 · [proof draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/3c7d371fadd4b94ec320aae99493006b684879d4/notes/2026-12-13-repeat.md) · [issue 50](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/50)

## Integrator checks

I checked the two paths from A₀ in Section 2. Reducing its first application and then the root appends h arguments after stripping the constant binders. Finishing the operator under its binder first instead appends 2h. Taking the latter as the only possibility would give the wrong answer at W₄. A zero increment must remain a separate case.

For the unique reading, each candidate core ends in an application to a tower with an operator that can reach a lambda. That excludes both protection and extra padding. The remaining candidates are inside actual cores. In the only core with multiple tower arguments, the head fixes exactly how many arguments must be present. The other interpretation has a different check. Each inserted H has an open operator x x to the left of its first inert constant, impossible at an ordinary protected occurrence. These tests do not use a bound on the number of external steps.

For termination, the head test has to return an original abstraction subterm. A merely convertible abstraction could have a much larger rank. In particular Rₙ of a constant function consumes one copy and recurs at n−1. At Mₚ applied to D, the computation either stays among towers or stops after one or two remaining arguments by recording a call. No recursive appeal at the same rank is needed for a larger diagonal.

The direct step and comparison checks in [issue 53](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/53) are separate finite evidence. No finite test here establishes the comparison theorem.

## Independent readings

[Core recognition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/51) and [rank and closure](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/52) are separate read-only assignments. Their verdicts are pending.
