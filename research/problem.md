# TLCA 7. Exact question

Is there a single terminating effective algorithm that returns yes exactly when the lambda translations of two input words are βη-convertible? See [Statman's statement, p. 1](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html).

## Input and semantics

For n = 1 or 2, a body is a finite nonempty ordered binary tree. Leaves are any of x₁,…,xₙ. An internal node is application. Order is n, even if a variable is absent or repeated. There is no such tree on zero variables. A proper atom is the pair (n, body). Bodies contain no atoms and no abstractions.

Each input is a finite nonempty ordered application tree over these atoms. There is no fixed bound on the number or size of distinct atoms. Both inputs may use both orders. No free variables, type restrictions or normalization assumptions apply.

Translate each atom to λx₁.…λxₙ.body and application to application. Compare modulo renaming of bound variables by the least equivalence closed under application and abstraction containing capture-avoiding (λx.M) N = M[x := N] and λx.M x = M when x is not free in M. Intermediate terms are arbitrary lambda terms.

Weak rewriting replaces a saturated atom by its instantiated body in an application context. Each such step translates to β steps. The converse for equality fails already for I = λx.x and A = λx y.x y. They are distinct isolated normal forms for forward weak rewriting and equal by η. The weak system is orthogonal, so distinct weak normal forms cannot be weakly convertible.

## What would settle it

Give a total computable test with both implications, or an effective reduction from an undecidable problem with both implications. A classical choice of truth values gives no test. Neither a fixed family nor convergence on bounded inputs suffices. [Scope notes](../sources/bibliography.md) distinguish earlier results. [Plan](PLAN.md) tracks routes and controls.
