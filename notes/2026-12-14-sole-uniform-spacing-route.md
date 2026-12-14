# Testing the spacing between long runs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `045222b80009ae6f23988223b239d4ab9010f319` · route before tests

Extend [direct jumps](2026-12-14-sole-uniform-direct.md)
in a positive tie at d≥3. On the E side select
(x^C y) x inside a V_e or use the initial y x at
C=0. On the F side select (y^{R+1} x) y inside
a V_f. For either selection permit every enclosing
application within that V if the selected branch
is its operator, or if the other branch is a
numerical operator in the corresponding row.
An appended argument costs one left choice.
A numerical operator n_t costs dt. At high t
the unary application sees a prefixed parameter
instead, taking one right choice then dt left.
Test the two spacings arithmetically, with
the two rows indexed by i and j=i+R−C.

* At an intermediate position in a ground E
  jump, a match to F_i forces alignment of the
  starts of its first **two** long runs. The
  only large blocks of the suffix come from
  high numerical operators, then the later F.
  Thus the gap from such an operator to the
  next large start, including that high block,
  must equal di−2. For a ground F jump use
  the same test with dj−2 after d−1 more left
  steps toward F_j from a proposed E match.
  If C=0 then F_j is itself the later target.
  Restrict the F suffix length in that case.
* Use [parameter identification](2026-12-14-sole-uniform-inherit.md)
  on the unary walks. On the E suffix any
  positive number of ordinary left steps
  remaining before a high operator or target
  rules out matching Z_{i−1}, since projecting
  once would fix the parameter by a context
  carrying a later target. At a high operator
  h with N prefixes compare its right child to
  that of Z_{i−1}. After dN steps and the
  short applications the first side reaches
  the next high operator or the target.
  If later than position di−2, use the same
  return obstruction. If earlier use the
  prefix observation and length exclusion.
  For U_j on the F walk first project d−1
  choices to get Z_{j−1}.
* Check the second and third slots separately.
  At slot two of F the initial extra high
  operator in the ground walk is n_i. In
  the unary walk it is σ^i z. At slot three
  the extra d-step layer is present only in
  the ground comparison. Test all cases,
  including positive and negative offsets,
  failure of spacing and the C=0 exception.
  Seek independent mathematical review.
* Reconsider the spacing test when equality
  holds. The last changed block, extra right
  child and parameter may distinguish some
  apparently ambiguous alignments.
