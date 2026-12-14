# Following a jump all the way to the terminal

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `96548f561828dc10ada1fe931592d59f648e1b92` · plan before tests

Keep the positive tie and the two syntax selections
of [the spacing proof](2026-12-14-sole-uniform-spacing.md).
Try at C>0 to replace the individual spacing tests
by a single comparison of finite lists. There is
at most one F selection in each slot since its
record is never numerical, and a path cannot turn
right past a nonnumerical operator. Prefer a
selection in V₂ if one exists.

1. After entering a selected V the ground path
   is left-only. On an opposing path hitting
   F_{i+R} without a previous later root the
   last K to supply this literal has to be F_i.
   Indeed an E predecessor via the leftmost
   y x would have to be E_{i+R}, already later.
   The last F must carry its maximum along the
   left path of V₂. Prove this by reconstructing
   the path from the product equations. Thus
   at a match to F_i the remaining walk must
   agree with the whole V₂ walk, and from E_j
   there must be at least one extra step.

2. For unary suffixes the corresponding path
   takes right choices exactly at large operators
   with left child r, as it reaches a later Z
   label on r. A left choice at such an operator
   cannot occur in a matched walk, since a proper
   intermediate position or the terminal cannot
   match r by [the parameter lemma](2026-12-14-sole-uniform-inherit.md).
   Neither can a right choice at an ordinary
   vertex with left child carrying a reachable
   target on r. Each right choice requires a
   large count in the first part of its right
   child's left trajectory, and many steps with
   positions unequal to r. Use these constraints
   to force the opposing walk on a formal hole.

3. A root U_j cannot supply the later target
   along the opposing suffix. Before its
   Z_{j−1} the left children are on a path
   through that high Z to r. The other sole
   candidate is Z_{i−1}. Choose its last visit,
   if any. Every remaining position must
   still carry a literal future target by the
   rise bounds. In its right child the first
   layers return to the core by left choices.
   Earlier attachments at the core have
   right children of bounded length. This
   forces use of the second product. In V₂
   at any proper nonnumerical operator
   a right turn would also have bounded
   right length. Recover exactly the same
   numerical path as in the ground argument.

4. If there is a V₂ path, show it excludes
   E_j and U_j on its own proper suffixes
   by strict length decrease. On an E suffix
   require inequality of the **lists** of
   distances up to the terminal. Ground
   alignment should force equality of
   corresponding entries. In the unary
   comparison distinguish every direction
   by the test in (2). Check examples which
   fail the old spacings but pass this new
   test, and seek an example of actual
   agreement of the lists. Request review
   for both applications.
