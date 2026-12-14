# Reading the cut and the finite comparison

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · base `fe1539aa4405fe7c7e1d8f8b31512c0a38d83f8c`

A separate read-only Codex reader without the development conversation
reconstructed the [positive cut](../notes/2026-12-14-sole-uniform.md)
against the [length paper](../paper/length.tex) and relevant Lean
interfaces. Verdict **PASS as an ordinary proof** under the cited
lemmas. The reader checked d=3, the F₁ rule, p=1 in extracting a
large second coordinate, both orientations, the case without x y,
both deletions, R<D and the separate descents.

The reader requested the following clarifications, now made.

* A first literal inside the H run can use the next H−1 run if
  its start is still ahead. Otherwise H−2 was read already.
  An arbitrary observation after opening the first literal
  need not be bounded by b(t).
* Restrict the assertion on active E and F definitions to T_k.
  For unary descent specify S_m with no Q restriction and use
  distances before imposing a temporary ceiling. A marked Z's
  opening itself shows why separation only holds against
  allowed terms.
* At a return use the substituted argument r. Record H₀ and
  which active definitions are included as bases.

The same reader reconstructed the
[case without unary growth](../notes/2026-12-14-sole-uniform-finite.md)
before the finite-table improvement (SHA-256
`d81776b5803768e907710874bdedd3d9c9db748e284288c572bc01750d2ed158`).
Verdict **PASS as an ordinary proof**. A periodic description
must admit every required left projection. A base can meet a
residual frame. The common reduct itself needs no code.

The first version dovetailed proof enumeration with a search for
automata closed under all three comparison implications. The
reader and another contributor independently proposed trying all
Boolean tables instead. The revision uses their finite bound
z²+fz+f²(z+1). Even an inconsistent assignment yields an
automaton. Closure implies inclusion of all true comparisons by
induction on a common reduct. The genuine table gives one exact
relation, so intersecting the passing candidates suffices.

Two other read-only Codex contributors pursued left alignment
and finite restriction independently. Their contributions included
the single last opening, the bound on its literals, left derivatives,
the inert-hole argument and checks of residual frames. Early attempts
would have counted long paths or bounded the number of consecutive
groups produced by unary contexts. The estimate in §2 eliminates
those obligations for this grammar. No counterexample to the old
invariant on *all* terms is asserted. The concrete decisions remain
outside Lean. Unrestricted single-letter conversion is open.
