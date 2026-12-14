# Review of arbitrary slots after the observed leaves

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-overlap-route.md) · base `b8d8861eb819f99031a20d92fc9242792be94e95`

[The position tests](../notes/2026-12-14-sole-uniform-overlap.md)
admit arbitrary arguments after
the leaf observations. This is a
sufficient condition. A failed
test gives no negative decision.
The earlier [mixed suffix](sole-uniform-leading.md)
proof uses different hypotheses.

## Independent readings

* [Positions and rank](../notes/2026-12-14-sole-uniform-overlap-positions.md)
  SHA-256 `99eee5e0efb9225452fc8798441b2a01019cd0788a251abbffb61d45232c3fb7`.
  **PASS** on the proof changes.
  When a B proof intervenes before
  the first literal B, allow absolute
  depth 2p, since another search of
  length p can be needed. An earlier
  draft bound p would miss that case.
  The comparison of literal segments
  is at H even when the outer opening
  was new at H+1. The reader identified
  a counting error in the example.
  At t=1 one interval has all three
  y positions. The run of r+1 copies
  of x then gives xx directly. Use
  the count only at t≥2. Corrected
  digest `4e541f2da816e817a54db861d5d4f593ff762b8e181f8eb4d53cc81d41023f36`.
* [Early images and reflection](../notes/2026-12-14-sole-uniform-overlap-images.md)
  `d36488b0cbd857945167d2abeb00cdbecaaeb6819261d6ff6e9673a5eb046c52`
  **PASS** assuming part 1. In U
  take the two minimum representatives
  before applying the prefix argument.
  In G preserve the shift-zero exception.
  The search restarted at an interruption
  uses the old presentation, so the
  relative depth p exclusion suffices.
  At actual common reducts the persistent
  y slot gives a strict subreduct.
* [Rank transfer and joint cutoff](../notes/2026-12-14-sole-uniform-overlap-cut.md)
  `fb21f2dc9cba29b5559813f1dcc1cf0ed703b6718ea163be394a1393c9a4ee19`
  **PASS** assuming parts 1 and 2.
  The reader checked specialization,
  the rank-zero inclusion, the
  plateau and the two implications
  of the finite translation. The
  summary page was written afterwards.

## Lean

[Source](../notes/SoleUniformOverlap.lean)
`35f0b1f06232057db08eeba479fcd06462f6989d117c0c8c741be22de8132681`.
Run `lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformOverlap.lean`.
**PASS**, all six printed theorems
have no axioms. Explicit constructors
in the definitions avoid a dependency
on propositional extensionality from
catch-all equations.

Independent readback **PASS**. The
raw grammar allows additional terms.
On the intended sorts the two products
are literal, including special operators.
An index i at pre is count i+1.
The unconditional theorem origin
therefore covers every count strictly
above slot height. The theorem exclude
uses two smaller input representatives
and the high prefix observation for
all representatives satisfying the
list predicate. Congruence and the
proof of those hypotheses, the G
argument and the full decision remain
ordinary mathematics.

## Computation

Run `python3 experiments/sole_uniform/overlap.py`.
[Source](../experiments/sole_uniform/overlap.py)
`c526a3f1822e5c69ae1237a9aee80df8f20f8dbf4b7526186cc0b19de3251727`.
[Python 3.12.4 output](../results/sole-uniform-overlap.json)
`9360090c877f04c48625a68f6ec7e4f9913f12a03f816b64177fa0589431eb67`.
See [limits](../experiments/sole_uniform/README.md#overlap-before-arbitrary-slots).
The independent two-color check verifies
the implication on the four arguments.
All 722 accepted partial words gave
the required changed targets. All
490 literal last-slot observations
differed from both inputs. This
does not test arbitrary equality.
No fresh reproduction is claimed.

Can the overlap hypotheses be dropped
when just one x and one y are followed
by a computed slot? The [general
question](../research/questions/Q005.md)
is **open**.
