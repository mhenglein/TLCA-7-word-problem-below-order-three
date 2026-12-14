# A right orbit can hide a positive stack

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `9ee35178aba0cc4f60a23e4adcb611a526c437e0` · route before proof

For A=y V y at a remaining
first-return tie, V uses both
mixed bottoms and always gives
a nonstack. The earlier zero
exception is no longer enough.
Every positive stack n_j also
enters an infinite right orbit,
now Q_j with the transition

    F Q_j(u)=Q_j(H_j(V*(u,n_j))).

1. Identify large positive indices
   along this orbit by observations
   with bounded left cost, arbitrarily
   far to the right. Guard both
   indices of a high positive pair
   against producing a larger index.
2. Recover the high stack run test.
   In V on a positive stack and
   a rigid input an x can be hidden
   by an operator on the stack.
   Charge for reading that stack
   through Q, using the least cost
   of a visible y in the reversed
   assignment. Establish the
   threshold before using it for
   alignment.
3. For two small stack ends compare
   the [first x paths](2026-12-14-sole-uniform-terminal-trace.md).
   For a small stack against a
   nonstack try forcing a repeating
   path towards the first x.
   Use actual long runs or large
   prefixes to rule out agreement.
4. Recheck both ceilings of
   [the hidden-slot proof](2026-12-14-sole-uniform-final-y.md).
   At the last intermediate position
   E can now have an infinite orbit.
   Compare rightmost leaves or
   force a shifted period. Verify
   all assumptions, separate
   partial results if necessary
   and record the unresolved cases.
