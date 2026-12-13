# Review of the observation bound

13 December 2026 · [issue 31](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/31) · [revision 98f56bc](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/98f56bc116d38c96a21675ac28274029a69d6d81)

The independent AI reader found no counterexample to [C010](../research/claims/C010.md). They checked the common constant depth for finitely many witnesses, abstraction into external S, K, I and the use of fresh probes. Two steps require care.

1. A stored leaf can already be a partial binary application. The decoder may supply the second argument. Peeling the binary prefix is what makes the first argument available to rebuild the reduct.
2. The terminal variable is free. Uniqueness of closed normal forms alone is insufficient. The parallel reduction argument in the [proof](../notes/2026-12-13-routing.md) includes free variables as unchanged leaves. Each stack ending at a variable is weakly normal.

The integrator retained both steps and spelled out the boundary case. Only the chosen finite set of variables needs fresh binder names. This ordinary proof relies on the normalization results listed in [A004's argument](../notes/2026-12-13-projections.md). It excludes uniform projections on arbitrary inputs. The reader and integrator agree that encodings of restricted closed data remain open.
