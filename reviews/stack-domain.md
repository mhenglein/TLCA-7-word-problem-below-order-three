# Reading the stack table

13 December 2026 · [issue 144](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/144) · [pinned draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e4012ca5752e01c6f8e162aa773cb0fe2088e841/notes/2026-12-13-stack-domain.md)

The independent reader checked the right-comb boundary cases and recurrences, including the identity application x y. They accepted the least-height proof for other trees and the bound from counting P occurrences when the body has at least three leaves. The reader's verdict was conditional. They requested a proof that undefined operands propagate through a nonerasing body.

The integrator added the [strict substitution argument](../notes/2026-12-13-stack-domain.md#1-exact-evaluation-by-finite-derivations) before appealing to invariance. The bottom-up partial evaluation is defined first, independently of weak rewriting. A leaf carrying an undefined argument reaches the root through applications of a strict operation. Both variables have such a path when needed. This proves invariance at the redex and then in context. It avoids assuming that the weak reduction itself evaluates the arguments first. No separate second reading of this addition is claimed.

The [conversion consequence](../notes/2026-12-13-stack-domain.md#4-connection-with-the-lambda-question) uses nonerasure and the named lambda theorems. There is no implication from existence of a weak normal form to existence of a lambda normal form.
