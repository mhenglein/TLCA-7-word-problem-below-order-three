# Review and handoff for the two-right decision

15 December 2026 · [#432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [#236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · TLCA-7-intact

**PASS, ordinary proof within the specified family.**
Start with [the theorem](../notes/2026-12-15-sole-intact.md).
The last slot is B y, d≥4, B has left depth at least three,
and the minimum cost of an eligible x in the earlier slots
is finite and no larger than the cost in B. The procedure
is uniform in the letter. The two input words may both
diverge. The earlier complementary-slot restriction is gone.

The [route](../notes/2026-12-15-sole-intact-route.md) starts
at main `0382706b6a36c134e8c5f92d9141f9d6d3245247`.
The proof is in `e700b5302117be53450761d0f632b31752b707e0`,
the sharper example and clarifications in
`6e08f17274e4dcbc82a44f1f65abbff9c4c91ed0`, and executable
controls and minor wording changes in
`f98d49193cb4ee22bb8372ca2827e02677367329`.
Use the working branch commits on current main after review.
The provisional draft at `60c5d41` only includes the work
through the square. Integration and publication are separate.

## Checks of the argument

Two readers attacked the ground and unary comparisons
independently before checking the written proof. A further
reader audited the resulting proof against the old uses of
intermediate exclusion. All three passed the proof after
checking the following points.

* [Ground lowering §3](../notes/2026-12-14-sole-uniform-spaced-ground-lower.md#3-small-representatives)
  and [ranked ground §3](../notes/2026-12-14-sole-uniform-spaced-ground.md#3-one-image)
  use the exclusion only on the specified walk. Keep the
  marked-root case at the full start, which can itself be
  a G. The earlier positions of the shorter Y walk are
  proper positions of the long walk.
* In the [complementary case](../notes/2026-12-15-sole-intact-child.md)
  the right premise exists at a J proof. A common context
  needs a different argument. The proposed high parameter
  still has the action ahead because q≤d≤l−t+d−1, even
  when q>l. Equality in the last inequality puts the
  parameter at the action itself, where its jump still
  contradicts equality. No general right-rank rule is assumed.
* In the [middle comparison](../notes/2026-12-15-sole-intact-middle.md)
  changing the floor for the necessary test requires literal
  reindexing before opening a raw. The residual list after
  2p choices starts with h₀ on the outside. A bare x is
  read before stripping. For an x operator compare the
  stripped action. A free root cannot match an exposed one.
  The two-image proof that actually transports the mark
  still uses the original floor. It gives the small shifted
  end on projection. There is no recursive loss of one
  floor at each encounter.
* At [fixed unary lowering](../notes/2026-12-14-sole-uniform-spaced-unary-lower.md)
  a U₀ child comparison uses a proper common subreduct.
  At [ranked unary lowering](../notes/2026-12-14-sole-uniform-spaced-unary.md#3-moving-a-representative)
  use the smaller J premises or the changed stop on the
  common-context walk. Only positive ordinary U now needs
  the strengthening at all d positions. The opening of U₀
  adds only low levels. The preceding reflection argument
  never needed the small-opponent exclusion.
* Two readers checked the [square](../notes/2026-12-15-sole-intact-square.md).
  At H=i its immediate child would need a representative of
  a free head even after shifting. Its index is then i+1.
  Hence moving the intact mark can preserve smallness while
  projecting either one of its immediate children fails.
  This does not assert a small presentation of every
  enclosing list. The uncompiled unary opening makes the
  two halves literally identical. The divergent controls
  use [C048](../research/claims/C048.md) for nonnormalization
  and [C121](../research/claims/C121.md) for the conversion
  interface.

This is a review of the changes on top of the
[wrap argument](sole-uniform-wrap.md). The earlier
[collision](../notes/SoleUniformWrap.lean) remains valid.
No shared formal inventory changed. There is no new Lean
decision theorem or full formal replay here.

## Computation

At `f98d491`, Python 3.12.4 on a clean committed checkout,
`python3.12 scripts/reproduce.py --output OUT` with a fresh
OUT outside that checkout gave **PASS** for infrastructure
(44 tests) and all 11 manifest experiments. The pre-existing
STATE length warning remains. Formal run **NOT RUN**.
The two [standalone commands](../experiments/sole_intact/README.md)
matched both the [new JSON](../results/sole-intact.json) and
[old JSON](../results/sole-uniform-wrap.json) byte for byte.
These standalone controls are separate from the manifest.
The new output SHA-256 is
`e10f6d6e8d8d92d29a1633bea3eb4327e3616deaff1ebced45abe4f3a2235c7a`.

An independent readback checked the nine source hashes and
case arithmetic. There were 792 complementary choices on
33 paired letters, 468 hits on directly evaluated U₀ openings,
3,432 splits on the left walk, and 736 middle tests. The
latter split into 192 bare x, 144 bare operands, 272 returns
to the end, and 64 each reaching stack and prefix actions.
The 144 literal middle hits used six **auxiliary** examples
outside condition 2. These are bounded projection tests.
The induction on proofs and the asymptotic bounds are ordinary
mathematics.

## Next decisive test

Use C from the [square note](../notes/2026-12-15-sole-intact-square.md)
and take

    V₁=V₃=V₄=y,      V₂=(y x) y,      B=y C(x,y) C(y,x) x,
    V₅=B y.

The earlier minimum is 1 but B has cost zero. Both
first-return tables have all four entries 2. To repeat the
syntax and table checks from the repository root run

```sh
(cd experiments/sole_uniform && python3.12 - <<'PY'
from exits import Body
from first_returns import special
from layer import spine
from wrap import cost
l, r = special(2, 2, 2, 2)
slots = ("y", (("y", "x"), "y"), "y", "y", (spine((l, r, "x")), "y"))
print(min(map(cost, slots[:-1])), cost(slots[-1][0]), Body(slots).tables())
PY
)
```

The old [layer property](../notes/2026-12-14-sole-uniform-final-y-cost.md#1-a-property-of-paths)
really fails at budget one. On an inert rigid second input
there is no path to a stack. On the resulting layer with
positive first stack n_k the choices F,L,F give n_k.
Indeed the first two applications in B on that rigid input
already give a rigid operator, so the last x is attached
directly. The same observation can be made in a long delay.
Test whether requiring the **specific** address F,L,F can
replace the old budget test, including at a competing
inserted delay. The failure above concerns this proof
property only. No impossibility of a decision for the example
or solution of [Q005](../research/questions/Q005.md) follows.
