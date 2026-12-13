# Reading the one-variable bound

13 December 2026 · [issue 82](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/82) · [draft read](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0b21974f61549ae9584a0f7c6418d5ae001e9bfc/notes/2026-12-13-ready.md)

A separate read-only researcher attacked the proposed bound and read the ordinary proof. This is the integrator's account. The reader found no counterexample to either the invariant or the sharper cut.

At a root contraction the proof needs both directions for a partial binary B x. A stack can be reached there exactly if one can be reached from x. The same applies to finding a reduct using at most one name. The reader checked the extension of the crossing argument to open terms, including a step at a leaf, and both cases for the two arguments. The application condition survives choosing either child and a probe on the side that was not ready.

The reader accepted the sharper argument because a new ready fork needs a bare binary as a left child, which is unavailable after the first failed prefix. The reader asked for two clarifications. The proof now states the zero-variable conclusion separately for j = 0 and explicitly mentions every subtree formed from the arguments in the small case. The integrator checked these two wording changes against the draft.

The reader cautioned that the pre-existing Lean proof for closed words alone does not verify open confluence. [Issue 83](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/83) addresses that point separately. The sharper assertion in Section 3 remains an ordinary proof. Neither argument bounds the number of distinct states an effective comparison might need.
