# Can an arbitrary rigid argument be replaced by a variable?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6959c3de861656cba09a5025f2739fd5bacc92ee` · plan before proof

Work in the **full** product equations for
P x y=x (y x V₂ … V_d), initially d≥3.
Neither K nor any unary index is restricted.
For the [ground reduction](2026-12-14-sole-uniform-retain.md)
we used a fixed number of questions independent
of the inputs. Infinitely many parameters
prevent applying it as stated to the unary
rules. Try to prove cancellation for contexts
on one rigid hole except at finitely many
classes, independently of the indices and
ground restriction.

1. For a fixed low bound on Q, check whether
   *all* U, Z, S and low Q templates have
   only finitely many distinct ground rigid
   subterms without the parameter. Also bound
   literal stack symbols, Q indices, prefixes
   on ground terms, and the ground left siblings
   of parameter-bearing right children.
   On two nonstacks large prefix counts should
   be on the original hole, so a repeated
   layer cannot introduce arbitrarily many
   different ground pieces. Check that mixed
   and zero layers preserve this.
2. Prove a fixed upper bound on observed
   prefix counts along any left walk starting
   at any K, also after a single right turn
   followed by a left walk. A high K may
   give arbitrarily large **stack** indices,
   which are different observations. Check
   uniformity in Q with unbounded stack index.
3. Use the projection π of the earlier
   [finite comparison](2026-12-14-sole-uniform-projection.md).
   If a proper context C on r equals a fixed
   ground sibling d, choose a smallest such C,
   allowing also the finitely many short left
   derivatives of d as targets. Then π follows
   the syntactic path to r. A departure at a
   unary name would yield a smaller hit on
   one of those derivatives. Along that path
   a large stack cannot appear. A large
   prefix observed on the left trajectory
   whose stripped right returns to a fixed
   ground sibling is also impossible before
   reaching r, by the same minimality.
4. Show every orbit of a fixed ground term
   under π either repeats or encounters one
   of those obstructions. At a large K a
   long sequence with stack entries must be
   followed until the first large stack. At a
   deviation into a high unary right child
   there should be a large prefix on the
   deviating argument itself. At a low
   deviation only finitely many new starting
   classes occur. Bound possible periodic
   returns from proper contexts the same way.
   Conclude formal cancellation outside a
   finite exceptional set for the full system.
   Seek independent review and negative tests.
5. For the unary boundary investigate whether
   a marked U may match an intermediate
   context whose left walk reaches the
   parameter **early**. This could identify
   that parameter with a spine residual
   on a different argument. Even if one can
   enumerate all such shifts, using them in
   a retained proof needs an additional
   argument. Keep any such assertion separate
   from the cancellation lemma.
