# Checking the disjunction theorem against the original input language

13 December 2026 · [issue 96](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/96) · [reviewed revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/28403c9dd74a7e6952bc3ea21f913a17011e7147/formal)

An independent reader inspected the Lean sources without building them. The files [Shift](../formal/FrontierResearch/Shift.lean) and [Disjoin](../formal/FrontierResearch/Disjoin.lean) are identical to those at the [candidate](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/327f539703a6d693bcd7f6999308a9562b559231/formal). The reader found no critical problem with scope or proof.

* The reader checked all cases of `J` in `read_equal`. A split between two leaves gives the label premise. Splitting a leaf against a fork would compare a label with a tree. That fails because a split at that level would compare I with a label or a tree. Head steps preserve the reading. Neither side is ready.
* `aligned` counts shifts independently. At a split, either phase has the tree as the right child. Equality of those children suffices for necessity. The proof makes no assumption that the phases agree.
* The reader checked the two sample streams for unequal shifts, the equal-shift case and explicit derivations for each of the three possible identifications. The open and closed statements use the intended quantifiers and full conversion.
* The integrator checked the constructors of `mixTag`, `mixHead` and `mixCall`, both directions of `gate`, the instantiation of [Traces](../formal/FrontierResearch/Traces.lean), and controls `eta_control` and `no_control`. The last uses K versus A and its reverse. The first uses A versus I on the right.

The reader found only the declared standard axioms in the inventory. Mechanical verification is separate under [issue 95](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/95). See also the [ordinary reading](collision.md) and [finite family audit](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/96). There is no dissent on the two implications. Nothing in this result settles the decision problem.
