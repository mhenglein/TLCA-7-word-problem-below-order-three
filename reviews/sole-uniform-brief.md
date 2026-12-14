# Review of the one and two slot calculations

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-brief-route.md) · base `8f4a11f1aa29ba1c362f76cfdd3594b895426760`

[The combined result](../notes/2026-12-14-sole-uniform-brief.md)
uses syntax tests on the actual
letter. The full one-letter problem
remains **open**.

## Ordinary proof

A separate reader checked the following
files on the base above. Hashes are SHA-256.

* [Counts](../notes/2026-12-14-sole-uniform-brief-counts.md)
  `66b95c8b7a5821c35348da1234633440759e3387105a9c8279236ef3c8466891`
  **PASS** including the all-x, all-y
  adjustments, literal stack exception
  and noncircular choice of representatives.
* [Products and closure](../notes/2026-12-14-sole-uniform-brief-products.md)
  `e14e82d5880638ee17076adcd0b6696b2a8db7e77dbac3698a1b7fa76eee5350`
  **PASS** on both implications, descent
  for unlike products, designated squares,
  closure, unary paths and alias handling.
  The weight cutoff is on names only.
* [Cycle](../notes/2026-12-14-sole-uniform-brief-cycle.md)
  `c46abbd3021b95a0908b8e18ba4eff9bff366dda44319b7e3c3e7de8976aba72`
  **PASS** on initial squares, deletion
  of a proper subterm and both directions.
  In particular Ω→P Ω implies an infinite
  reduction, but gives no warrant to
  identify Ω Ω with Ω (Ω Ω).

## Lean

[Single new module](../notes/SoleUniformCycle.lean)
`c9fa79adb2d3fe7d02aeb352bf4b5a9f6d5695347734c366c5fa32002405a6bd`
**PASS** in Lean 4.33.1 and **PASS**
in independent semantic reading.
The imported formal tree is
`7a45f1aeb126e022da61230635454bae5f3907a9`.
From the repository root with the
pinned toolchain available to elan,
the commands are

```sh
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/work/brief-olean"
set -e
mkdir -p work/brief-olean/FrontierResearch
for part in FrontierResearch FrontierResearch/{Lambda,Substitution,ChurchRosser,Head,Traces,Orbit,SoleRank,SoleClock,WeakOpen,SolePrefix}
do
  echo "building $part"
  lean +leanprover/lean4:v4.33.1 -j1 --root=formal -o "work/brief-olean/$part.olean" "formal/$part.lean" >>work/cycle-deps.log 2>&1
done
lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformCycle.lean
```

`Uses` restricts both [open inputs](../formal/FrontierResearch/Head.lean)
to variables, this binary letter
and application. The body uses
the outer binder as x, the inner
as y. [Convert](../formal/FrontierResearch/Lambda.lean)
allows β and η in all contexts
and unrestricted intermediate terms.
[The imported criterion](../formal/FrontierResearch/SolePrefix.lean)
applies at one argument after y.
It gives a weak common reduct in
the forward direction. Evaluation
preserves each step by `contract`.
In reverse, `mulReal` lifts the product
to conversion of representatives.
The special initial table `seed`
is used only when a stack can be n₁.
The values may be large. No efficiency
claim is made.

The six axiom reports give just
`propext` for `contract`, and
`propext`, `Quot.sound` for `mulReal`,
`criterion`, `correct`, `separate`,
`returnAfterTwo`. The last two
check both signs for the displayed
three words. No nonnormalization
theorem is asserted as a Lean result.
The proofs are for the one specified
letter. The other cases remain ordinary.

## Finite checks

[Commands, inputs and limits](../experiments/sole_uniform/README.md#short-bodies-and-equal-final-leaves)
and [output](../results/sole-uniform-brief.json)
`ba989daf42b50a5657047c957e287723f6f1eb8fba8ef57b9b1ed5e4651981d3`
include both program digests and
the Python version. The direct check
of the contraction against the table
passed at 20,100 stack pairs across
1,005 letters. There were 9,045
parameter paths in U. All 367
letters with equal bottoms only
passed all four evaluations.
These checks have no implication
of necessity. No clean reproduction
is claimed.

**Next question.** At the omitted
periodic core with equal operators
can a stream product inside its own
proposed predecessor change that
predecessor?
