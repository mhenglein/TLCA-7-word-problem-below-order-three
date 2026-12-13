# Independent check of the nonlinear stack proof

13 December 2026 · [issue 49](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/49) · [source reviewed at 0d00244](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0d00244da504393144600f839fdfca02b644d293/formal/FrontierResearch/Nonlinear.lean)

An independent AI reader inspected the Lean statement and proof against the [problem](../research/problem.md) and the nonlinear case in [the identity lemma](../notes/2026-12-13-numeral.md). This was a static review. The integrator ran the build and replay separately.

## Scope read back

For a right-associated stack s of bare binary atoms, the terminal body must repeat a variable. Each prefix must use its first argument. If g is βη-convertible to s, then no nonempty application tree over copies of g is convertible to I. The input g can itself be a mixed word. No normalization assumption is needed.

The reader found no scope or invariant error. In particular, `Has` follows application edges only, so two occurrences cannot be paired across a binder. `Safe` asks for richness at each binder. Substitution preserves it, and the result of each forward contraction is also rich. The conversion argument uses Church-Rosser because safety need not be preserved by expansions. The normal form I is unsafe.

## Tests and limits

- `double_example` excludes (K W)(K W), where W x y = x y y. The inhabited stack includes an erasing outer prefix.
- `dropping_example` gives F W ≡ I for F x y = y. Dropping the first argument can erase the terminal.
- P F with P x y = y x (x x) gives the numeral one. Its stack ends in F, whose body has no repeated variable. P need not be available as a suffix. This agrees with the calculation in [the objection record](numeral.md).

The review leaves extraction of the stack, other terminal cases, the chain argument and the numeral theorem outside the formal result. The theorem does not compare trees over several different generators.

## Integrator check

[Clean replay](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/60756ea3082ef2f07e1417ea26aac4d5e3743cc5) used the same formal sources as the reviewed commit. See the [receipt](../results/nonlinear-check.json) and [exact declaration inventory](../formal/audit.json). The final exclusion theorem depends on Lean's propext, Classical.choice and Quot.sound. The substitution results and the two positive controls `inhabited_stack` and `dropping_example` have no axioms.
