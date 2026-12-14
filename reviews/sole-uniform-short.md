# Checking the two-position rule

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [argument](../notes/2026-12-14-sole-uniform-short.md) · base `73e596d3057b131b5ba8f92104d7c5fea3de965e`

Two read-only mathematical readers checked the extension relative
to the [local cut](../notes/2026-12-14-sole-uniform-local.md).
Both passed their parts as ordinary mathematics. SHA-256 after a
clarification in §3 is
`4a64d7eb415d1365a5b3071a0d580f73782626964f7747362183a44d78154c81`.

* The reader of §§1 and 3 checked the double prefix, the two
  representative steps and the identity at D. An earlier wording
  suggested a literal σ F_{1+R} survived. At V=((y (y x)) y) y
  the selected subterm gives σ F₂, but V at the zero stacks
  gives Q₀(F₂). Only the literal F₂ is needed. The revised
  statement accounts for prefix removal. The upper bounds,
  unary right length 2k+1, path to the stripped V and the
  finite comparison passed.
* The reader of §2 checked both possible second products at E₁
  yielding left D with a nonstack argument. At F_i, i>1, the
  innermost H layer is J(Q_{i−2}(w),V(n_{i−2},σw)), contributing
  two stars. The second run starts at 2i−2. For an opposing
  K(e,0) or K(e,1) the borderline offsets 2e−2 and 2e start
  one place into the next group. The changed height allowance
  covers D, including reversed extraction and the case without
  x y.

See [direct tests](../experiments/sole_uniform/README.md#two-arguments).
No new machine-checked theorem is claimed here.
