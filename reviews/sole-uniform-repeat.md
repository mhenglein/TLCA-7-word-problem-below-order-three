# Review of final copies

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `b96754da2149b6cb1fd13ae06f17a5366a207282` · [route](../notes/2026-12-14-sole-uniform-repeat-route.md)

The [ordinary proof](../notes/2026-12-14-sole-uniform-repeat.md)
extends the [two-slot argument](sole-uniform-layer.md)
to any final list of leaves containing
both variables after at least three
arbitrary arguments. After two it
requires a nonleaf operator in V₁.
This admits growth from either side
at once. The [leaf decision](sole-uniform-leaves.md)
alone would require leaves throughout.

## Independent reading

SHA-256 `dae0845ae74b692882a8d260969526a03afeb0f91a5248245ff0f73f2dc4090a`.
**PASS** for both orders conditional on
the five earlier parts. At a proper
intermediate R in U, P_t gives a test
before entering the parameter. The
extra G outcome n₀ fits the symbolic
syntax. At exact depth s, charging
s+1 at B gives all the repeated
comparisons with rank at most n−s−1
and covers reassembly even at n=s+1.
The rank-zero argument does not use
positive-rank retention. Clarified
that the symbolic expressions in the
exclusion are in D_b. Final digest
`c896b62544474d34cfbecee47f2d6cebeef7f10677364ada6f3e7636335f6e20`.

## Checks

Run `python3 experiments/sole_uniform/repeat.py`.
[Source](../experiments/sole_uniform/repeat.py)
`8c1bf41ac7028092722e14a2df8d316bef0fe3c659db208b95a0fb88c6a711b0`,
using layer.py at the digest in
[the output](../results/sole-uniform-repeat.json)
`f3f4051ad359bbfe3ca5242a468f7b54e18c1317c677009cece5717c0ced0c0f`.
Python 3.12.4 checked 1,960 openings
and 12,740 slot choices per specialization.
The earlier observation was tested
at 4,230 positions. See [limits](../experiments/sole_uniform/README.md#repetitions-at-the-end).
The repeated case changes the hypothesis
of the earlier Lean crossing lemma.
Only the ordinary proof is used here.
No new formal comparison or fresh
reproduction is claimed.

The next question is whether two
earlier products suffice even when
the second returns a prefixed value.
The [general problem](../research/questions/Q005.md)
is **open**.
