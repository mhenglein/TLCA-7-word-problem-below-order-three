# Decision from the last two arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-layer-route.md) · base `a222e5e25e60d857b622c58f7fd9254b324d6fdc`

## Finding and limits

The [theorem](../notes/2026-12-14-sole-uniform-layer.md)
is an ordinary decision for lists ending
in x,y or y,x. The first argument
may be y or contain both squares.
At d≥5 there are no other restrictions.
At d=4 a nonleaf operator in V₁
suffices. In particular at V₁=y,V₂=x
the penultimate projection in this
argument genuinely fails at d=4.
We do not claim undecidability there.
The [guide](../notes/2026-12-14-sole-uniform-guide.md)
records the different earlier cases.

The planned stack cut followed by
a prefix cut simplifies to a single
band with four types. Size decreases
on the two recovered arguments remove
the need to bound every left walk.
This addresses the risk in the route
from an unbounded left walk on stacks.
The proof avoids both the earlier
positive cut and the two-column tests.

## Separate readings

All digests below are SHA-256.

1. [Values and bounds](../notes/2026-12-14-sole-uniform-layer-values.md)
   `40cd959306e94de8e1a0d556611f2921396010b116edbfaf57f9c8862ec64cb2`,
   [reflection](../notes/2026-12-14-sole-uniform-layer-reflect.md)
   `961228e8f8787f6a1d8d9bc9149ce9dd32816c6b68c7d073457459e0c7475e5c`.
   **PASS** on both orders and specializations,
   disjointness, exclusion of returns,
   identification of lists and fixed
   reflection. Clarified the bound in
   part 1. A nonpure input keeps the
   product nonpure although a special
   index can change. Final part 1
   `b99423f574dbba988c589b3ea97171fc3af9cb3a59530fe21e300f967e5749ad`.
2. [Rank](../notes/2026-12-14-sole-uniform-layer-ceiling.md)
   `a9b809c0f8fea7b079362874e70cc0fc988ded345982e3ec1a220fe3ccb71b5c`,
   [retention](../notes/2026-12-14-sole-uniform-layer-retain.md)
   `0dcea939950b5fb580ad6fa66752139f547ec315091dbbd44beba8aa9cdb9abb`.
   **PASS** conditional on 1. At the
   exceptional projection two choices
   pay for restoring R, with congruence
   at rank one. The inclusion on successes
   uses rank zero alone. Both orders,
   all four marks and the 4w+1 edges
   were checked.
3. [Translation](../notes/2026-12-14-sole-uniform-layer-finite.md)
   `723cd79ff581999ce2670a5ef5d8a955375a6978536ed9a12944c770397b9c4b`.
   **PASS** given part 4 and the
   [finite lemma](../notes/2026-12-14-sole-uniform-spines.md).
   An independent construction suggested
   naming the whole product on a stack.
   The reader verified both implications,
   including free names and extra
   intermediate syntax. Recursion on
   two nonstacks decreases the sum.
   Designating both repeated bottoms
   avoids a call on equal high counts.
   Each U still reaches its parameter
   even through C or S.

## Conditional Lean result

[Source](../notes/SoleUniformLayer.lean)
`71fdc14a0a1a076e7cf045c817d32d264a61e6c579bec8088577812232c9bf25`.
Run Lean 4.33.1 on the standalone file

    lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformLayer.lean

Final check **PASS**. The five reports
for projB, joinLeft, lastLevel, separate
and noReturn each list no axioms.
The initial derivation using standard
maximum inequalities depended on
propositional extensionality. Direct
inequalities remove that dependency.

For the hypotheses of Model take the
class of a term at the chosen ceiling.
Tree height counting endpoints serves
as size. Store B in *written* slot
order. A positive prefix of count p
has field p−1. The atom fields separate
ordinary level from identity, so n₀,z
and the ambient special constants all
have different tags at level zero.
Use other for an ambient R. One can
include unsorted syntax, allowing B
to open only at well-sorted operands.
Well-sortedness is preserved and
reflected by an opening. The same
common-reduct argument works. The
layer and app alternatives then
follow by inspecting a common root.
For cross the B necessarily opens
and the left term agrees with
J(C(a,b),e) from part 1. Its C
level has the required additive bound.
This interpretation of the hypotheses
is an ordinary argument.

At m=b in part 2 every specialized
nonpure expression there has a Mark.
A high value has at least N prefixes,
and its list has length N with
N−1>m+h. The two orders of the list
are explicit. At J and B prefer
an occurrence to the right. If only
the left is nonpure, its sibling
has levels through m as required.
The checked conclusion gives both
disjointness from representatives
through m+h and nonreturn to the
chosen argument. The theorem assumes
the single-opening class laws. Lean
does not check confluence, the model
interpretation, the cutoff or the
entire decision here.

## Controls

Run `python3 experiments/sole_uniform/layer.py`.
The [source](../experiments/sole_uniform/layer.py)
`fd2d5356083f637de88bf5105be9cbb9680e78dc47215a081a7c31d27e70b9c9`
on Python 3.12.4 gave [output](../results/sole-uniform-layer.json)
`8fbf1e7516966a57bf550381b37e4ab2b96e2f4b456ac7cc9b6b7f73bbe5cc02`.
See the [loop limits and negative control](../experiments/sole_uniform/README.md#a-single-layer-for-both-sorts-of-argument).
The 14 letters include both slot orders,
an initial y, both squares, and all
three tested lengths. There were
504 contraction checks, 4,368 product
translations and 2,016 openings per
specialization. The compiled checks
are local. No test enumerates entire
common reducts to the ceiling.

The first reader separately checked
the Lean hypotheses on the unsorted
extension, strict descent and both
orders in U. **PASS**. The reader
verified the source hash and all
loop counts by static analysis,
including the C and S calls. The
cache peak and Python version refer
to the original run only. No fresh
reproduction claimed.

## Next question

Does repeating the final argument
still permit both projections to
decrease on arbitrary representatives?
The [general question](../research/questions/Q005.md)
is **open**.
