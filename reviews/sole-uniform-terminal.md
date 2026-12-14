# Review of cancellation at high levels

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-terminal-route.md) · base `e6fb77882b45bc2ca78e07163264938903128ca6`

[Cancellation](../notes/2026-12-14-sole-uniform-terminal.md)
`e946b3eeb0f8afecb557f50efc2554bf4785e456e0bfdae734dd97d8fe15fd67`
is an **ordinary theorem**. It uses
[C121](../research/claims/C121.md),
the whole products and the preceding
[second-slot comparisons](sole-uniform-second.md).
The application to the d−1 prefix
uses the earlier transport of minimum
paths. No uniform decision of the
whole family is claimed.

## Independent readings

* [Trace](../notes/2026-12-14-sole-uniform-terminal-trace.md)
  at `56b70dd2a518e4b54673a299de1fa67c83cd6390cd320c81f07beed5aad031b6`
  passed the path and numerical
  checks. A second reader found
  a **scope error**. If only stack
  indices through S are allowed
  on U,C, the path at j=S+2
  can stop at its first U.
  The correction at
  `32bcc29ac92d0ecd2a142576f0a92d8384f545b36e0a097ff758d8728e5348e5`
  allows the mixed rules through
  b+h+1 when proving an exclusion.
  It preserves the two unary ceilings.
  The correction was rechecked.
* [Invariance](../notes/2026-12-14-sole-uniform-terminal-read.md)
  `411fc032b3a67302945e2583c170dfaa3c8780f5a3e05268aca65801cda00bf9`
  **PASS** with that bound. The
  extra step before the freshness
  test handles a low U at the start.
* [Periods](../notes/2026-12-14-sole-uniform-terminal-orbit.md)
  `fd5241714569503f834a672e7da0ac2ac4775a9aa336a0df9eb09682dcaa3859`
  **PASS** on arbitrary counts and
  parameters, both heads and the
  finite ground representatives.
* [Stacks](../notes/2026-12-14-sole-uniform-terminal-stacks.md)
  `18137c198f457afca827cc4f46b32609ea5ce34de5cd5c9a10b48aa8a1f8b4fc`
  **PASS** on the two successive
  thresholds for positive indices
  and on both zero exceptions.
* The theorem received a separate
  **PASS** including removal of
  the bound on j in the unary pass,
  open words and the f+1 offset
  of the second source. In particular
  the unrestricted unary comparison
  uses all mixed rules.

## Formal scope

[Lean](../notes/SoleUniformTerminal.lean)
`50f1aab8d93a7342d5eeff40766101fbd38e459790b1084820aba6c4b0866675`.
`lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformTerminal.lean`
**PASS**. The reports on extend
and period are empty. After replacing
the arithmetic tactic with direct
identities, onSegment, earlier and
exclude use only propext. Independent
readback **PASS**. This checks the
y-headed alignment contradiction in
part 3 §3 on classes, taking p,q in
the file to be the two stripped
terms and Q the larger count.
The defined walks allow any completion
of L elsewhere. The application gives
s=d(q−p) in the notation of the note
and supplies observe, high and pure.
These hypotheses and all remaining
cancellation steps are ordinary proofs.

## Computation

[Commands and bounds](../experiments/sole_uniform/README.md#last-layer-of-a-high-action),
[source](../experiments/sole_uniform/terminal.py)
`2b88a3c04141cf039e80501859d6888e43d63568157d67bab0bf51659ac57f37`,
[output](../results/sole-uniform-terminal.json)
`146c4f0b95a6c941ef8e6e7f8a2f2d7192497db674d92c659e3fe62449f799a4`.
The initial breadth limit left 79
ground and 73 unary comparisons
**UNKNOWN**. Adding the left walk
settled them all. **PASS** on 96
first slots and 10,656 mismatches
per pass, greatest observed depth
55. Independent static review
**PASS** on the counts and test
for an actual mismatch. This is
bounded evidence only.
Clean reproduction **NOT RUN**.

The unrestricted question is
**open**. Can the recovered end
be used to lower a ceiling even
where a match enters a slot?
