# Controls for the uniform decision

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [proof at positive rise](../../notes/2026-12-14-sole-uniform.md) · [finite case](../../notes/2026-12-14-sole-uniform-finite.md) · [second y](../../notes/2026-12-14-sole-uniform-second.md)

See the [case guide](../../notes/2026-12-14-sole-uniform-guide.md)
for the combined decision on P x y=x A, A=y V₁ … V_d, d≥1,
with no x x or y y in A, and the precise proof status.
The first two controls concern P x y = x (y x z V₃ … V_d),
d≥3, z=x or y. No tail contains x x or y y. The list may be
part of the input. A positive tie of the old bounds is allowed.
The tests below try to falsify particular steps in the proof.
They do not implement the full decision algorithm.

## Direct evaluation

Run from the repository root with Python 3.12. No seeds or
third-party packages are required. The JSON includes source
hashes and the interpreter version. The scripts are standalone
and outside the shared manifest.

```sh
python3 experiments/sole_uniform/check.py
python3 experiments/sole_uniform/positions.py
```

[Product output](../../results/sole-uniform-products.json) at
the [proof revision](../../notes/2026-12-14-sole-uniform-route.md)
with the new scripts. For each z use all 224 allowed single tails
on one through five leaves. Include eleven named controls, counting
test cases rather than unique letters. The four positive ties have
D−C equal to 0, 1, −1 and −2. Test each with separate and combined
tails. Include R=1<D=3 both ways, and the actual last example of
the length paper. The arithmetic labels refer to the two-copy
tests even when rerunning the tails with z=y.

* K(i,j) for 1≤i≤3, 0≤j≤2. Compare the literal K support and
  left group in a direct product DAG to the numerical record
  test and spine formula. Check b, the lower bound on each
  literal, the support alternatives and the required F jump.
* Q_j(F₁) for 0≤j≤2 and Z_i(F₁) for 1≤i≤2. Check the exposed
  left child, support, stack and unary bounds.
* For U,V in {P, P P, (P P) P} compare the product value of
  (P U) V to raw body substitution by finite proofs. The raw
  body and operator calls share the product evaluator. This is
  a consistency test. The numerical support predictor does not
  share that evaluator.

Across both lists the run passed 4,230 constant tests, 2,350
unary openings and 4,230 root contractions. The largest DAG
had 166,973 nodes. The per-letter cap is 400,000 nodes, and
the contraction proof depth is capped at 16. Exceeding either
raises an error. A preliminary wider sweep with i≤4, j≤3
hit the DAG cap at y (x (x (x y))). That run is inconclusive.

**Divergent controls.** Put T=(P P) P. A root step gives
P A(P,P). This is an affirmative comparison, included in the
contraction tests. The body A(P,P) starts with T, so iterating
at the retained occurrence gives an infinite reduction. T T
also admits one. Both variables occur. By the nonerasing
argument in [C049](../../research/claims/C049.md) there is no
βη normal form. The value of T is σF₁ and that of T T is
rigid, so this second comparison is negative. All 470 instances
showed this sort conflict. The argument applies to every
letter in the displayed family.

## Large coordinates

[Position output](../../results/sole-uniform-positions.json).
Use the eleven controls at both z choices and m=3. Set the
bounds as in the proof. Check the active F and E rules, both
possible positive successors through b and the first
coordinate crossing at a. Independently search for the
literal string of observations of a run of index H−c, taking
H=s,b,b+19 and r=a,a−L. Use the first 2r+3 groups in the
sequence of K(r,H). Compare all positions to the formula and
test five wrong second coordinates over three groups each.
The script uses the numerical observation formula tested
against actual products on small inputs above.

All 19,976 active F and E cases, 4,816,008 other positive
pairs, 636 stops, 1,176 aligned starts and 5,880 mismatches
passed. Two earlier assertions were too strong.

1. For H>s, u>0 can still put H−u at or above s. With the
   high coordinate first the smaller coordinate a−u−1 is
   disallowed until u>H−s. The proof only excludes u=0.
2. At z=y, K(384,95) and K(384,1) agreed for the first
   two groups of the latter in one control. Its following
   F group matters. The third group distinguishes them, in
   agreement with the alignment argument.

[Lean scope and audit](../../reviews/sole-uniform-lean.md) and
[independent reading](../../reviews/sole-uniform.md) distinguish
the numerical theorem from the concrete decision proof. The
[unrestricted question](../../research/questions/Q005.md)
is open.

## Arbitrary second argument

The [local argument](../../notes/2026-12-14-sole-uniform-local.md)
drops the restriction on V₂. Run
`python3 experiments/sole_uniform/local.py` with the same
interpreter. [Direct output](../../results/sole-uniform-local.json)
includes hashes of the two Python sources.

Use each of the 46 allowed nonleaf second arguments of up to
four leaves with each third argument x, y, x y or y x. Add
12 controls at d=3,4 with rise 1 or 2 in V₂, including a
preceding record or an enclosing prefix. Counts include
repeated tests. At each of the 196 lists examine the same
nine K and five unary rules as above. The opaque hole is
K(17,21). Also test n_j for j=0,1,2 on both sides of the
hole with zero, one or two prefixes. The B_m parser considers
all splittings of a trace into permitted words. It tests
the R_j membership of each mixed product and the required
suffix at each J with a stack argument or Q in the resulting
DAGs and unary openings. No K is opened at the hole.

The run passed 1,764 K openings, 588 paired F runs, 980
unary rules, 3,528 mixed contexts and 4,982 local safety
tests. In 32 cases the specified path reached the stripped
second argument containing the higher Z. The peak DAG
had 11,774 nodes. These tests cannot establish
the uniform bound on pieces or the projection argument.

## Two arguments

For the [short case](../../notes/2026-12-14-sole-uniform-short.md)
run `python3 experiments/sole_uniform/short.py`. The
[output](../../results/sole-uniform-short.json) gives the three
source hashes and interpreter version. Use the 46 admissible V
with two to four leaves and three more five-leaf controls. For
G=(y (y x)) y these are G y, y G and (y (y (y x))) y. Check
K(i,j) through i=4,j=2, including both shapes at D. For the
numerical case at D compute extra records from a second pass
with y set to the value of V at two zero stacks. Compare
positive groups and both runs of F_i for i>1. Repeat the five
unary tests and nine contraction tests with the double prefix.
The proof depth limit is 24.

The checks passed 588 K openings including 147 pairs of F runs,
245 unary rules, 8 selected paths and 441 contractions. The
peak DAG had 17,818 nodes. A preliminary run over all V up to
five leaves hit the 400,000 node cap at x (x (x (x y))) during
the attempted D comparison. That run is inconclusive.

## Nonleaf first argument

For [the whole-tree test](../../notes/2026-12-14-sole-uniform-mixed.md)
run `python3 experiments/sole_uniform/mixed.py`. The
[output](../../results/sole-uniform-mixed.json) records the three
source hashes and interpreter version. Use all 46 allowed V₁
on two through four leaves, with each of x, y, x y or y x as
V₂, both alone and followed by y. Add twelve named controls
at d=2,3 with a potential internal or spanning rise. Counts
include repeats. Check the nine K and five unary openings,
including the stripped lengths of the two Z and Q₀ right sides.
The exceptional D opening uses separate records on the second
argument, then on A with the new stack indices if necessary.
Check the nine contraction tests with proof depth limit 24.

The checks passed 3,420 K openings and 3,420 contractions,
1,900 unary rules and 1,140 lengths over 380 test lists.
There were 61 double-prefix cases, 24 lists of positive rise
and 7 where a rise crossed the first two positions with
no rise in either argument. The largest DAG had 114,641
nodes. These computations test the product, records, support
and length calculations. They do not search for all paths
or prove separation at any simultaneous increase.

## Hidden contacts

Run `python3 experiments/sole_uniform/hidden.py` for the
[side-branch proof](../../notes/2026-12-14-sole-uniform-hidden.md).
The [output](../../results/sole-uniform-hidden.json) gives
source hashes and interpreter version. Take each nonleaf V₁
of up to four leaves with V₂ from x y, y x, (y (y x)) y,
retaining lists with both orientations. Add fourteen longer
lists from seven choices of the left path in V₁, both with
and without a visible x. The numerical test uses the actual
maxima on the whole argument. Some short controls have R=0.

* At each of four positive assignments a,b=1,2 compare the
  route computed on the product DAG to the length predicted
  by the syntactic list of labels and gaps and the bottom
  orientation.
* Use K(17,31) as inert hole and t=1,2. Breadth-first search
  at W_t gives the contact cost. Strip nonstack prefixes
  at zero cost. Explore both children without pruning by
  μ, availability of a record or the expected indices.
  The search must find a stack within H(d(t+1)+1).
  Test W_t with p=0,1,2 prefixes on the argument up to
  one step less than that shortest cost. Test both mixed
  orders with n_{t+1} and the same prefixed argument
  through that cost. A shorter contact or a stack at the
  forbidden depth is a failure. Test μ on each block and
  the lower bound on its nonempty residuals.

The run covered 86 lists including 12 positive ties, 6
without a visible x. It passed 344 positive groups, 172
contacts, 516 block comparisons, 1,326 residuals and 1,032
delays, with 12,725 distance expansions. Peak DAG size
was 234,201. The maximum contact cost was 9. The state cap
is 50,000 per search with the unchanged 400,000 DAG cap
per letter. A trial with t through 3 and both t+1 and t+2
for the delays hit the DAG cap at (x (x (x y)), y x).
That wider trial is inconclusive.

## One position

Run `python3 experiments/sole_uniform/one.py` for
[the nonperiodic cases](../../notes/2026-12-14-sole-uniform-one.md).
[Output](../../results/sole-uniform-one.json) includes the
interpreter and source hashes. Use all mixed nonleaf V
through five leaves, excluding the 28 periodic cases in
this range. Add three noncomb controls, two at positive ties.

* For 167 noncombs compare root contractions by the nine
  tests on P, P P and (P P) P with proof depth 24. Check
  K through i=3, j=2, omitting D when appropriate. Count
  the replacement only on an actual (1,0) record. Check
  the positive-group prediction at both coordinates positive
  and the Z length and bound at indices 1,2,3.
* For the 30 combs use actual right-to-left numerical
  evaluation up to the first nonstack. Check every
  positive-left pair i≤7,j≤7 except (1,0) against the
  table. Follow up to 200 transitions to a repeated vertex
  with the specified cycle entry or four visits to the
  specified progression. Test nine root contractions with
  stack indices 0,1,2 on combs of height at most 3, and
  the (0,0) contraction at height 4.

The run passed 1,503 noncomb and 142 comb contractions,
1,435 openings, 668 groups, 501 unary lengths, 825 cycles
and 825 progressions. Peak DAG size was 40,949. Testing
the nine contractions on height-four combs too reached
the 400,000 node cap at x (x (x (x y))). That attempted
extension is inconclusive.

## Periodic prefixes

For the [periodic branch](../../notes/2026-12-14-sole-uniform-periodic.md)
run `python3 experiments/sole_uniform/periodic.py`. The
[output](../../results/sole-uniform-periodic.json) gives the
interpreter and source hashes. All 60 choices through m=3
are included. Compare each stack of index 0,1,2 and each
phase with every such operand by one root contraction.
For each phase test four rigid parameters with 0,1,2
prefixes. With t=ω₀ these are t · t, t · n₀, J(t · t,t)
and J(t · n₀,n₀). Test actual products against the raw
template C, the untrimmed outer application on the
exchanged chain where needed, λ, the stream equation and
a second return at zero prefixes. The two computations
share ordinary products. Check T versus P^N T and P T
on these divergent examples.

The auxiliary comparison here tries direct proofs through
depth 80. An earlier attempt through m=2 stopped at that
cap at x (y ((y x) y)). The revised test detects a repeated
pair on one branch. This gives a genuine negative for the
auxiliary comparison because a true required child has a
strictly smaller minimum common reduct. For equal Q or Z
roots take the parameter, using its reduct if the name
survives, and the exposed left child otherwise. At different
roots a true rigid comparison must have an exposed J or
matching L,B label in its common reduct, with the child
reducts proper subterms. Identical roots as entire values
stop immediately. This argument does not give a general
depth bound. The depth, 5,000-pair trajectory and 400,000
node caps all raise errors. No other failure to find a proof
is interpreted as inequality.

The revised tests passed 3,220 stack and stream comparisons,
3,072 ordinary-operand stream equations, 1,536 exchanged
chains and 1,024 double returns, encountering one repeated
pair. The largest DAG had 60,129 nodes. These are checks
of the specified cases. The decision proof uses the
finite automaton for arbitrary auxiliary comparisons.

## Diagonal products

Run `python3 experiments/sole_uniform/diagonal.py` for
[the pure-comb extension](../../notes/2026-12-14-sole-uniform-diagonal.md).
The [output](../../results/sole-uniform-diagonal.json) includes
hashes and interpreter version. Use the 48 allowed mixed
trees through four leaves including the two leaves. Pair
each with x x in either order and with y y last. Add
four single pure X arguments, eight pairs of pure arguments
and twelve longer controls. Include a comb on the second
position with the double-prefix convention and both kinds
of repeated argument together.

* Compare the nine root contractions with ordinary body
  substitution through depth 32, so the designated S
  replacement is used by only the product side at the
  outer step. Shared inner products make this a consistency
  test. For the four V₂ leaf controls, T and T T both
  diverge as in the first section and have different sorts.
* Compare the off-diagonal support at K(i,j), i=1,…,3
  and j=0,…,2 to the numerical records. Check the positive
  groups and two F runs. For an unequal pair of positive
  assignments with x y present, search the DAG for a path
  to the selected ordered pair all of whose vertices have
  that pair or its swap as first left literal.
* With K(19,23) for an opaque hole, test both mixed orders
  at prefix counts and stack indices zero through two.
  Test Q through three and S,Z at 1,2,3. On every rigid
  subterm with that hole require that its first literal
  is the hole. Check local safety allowing low singletons.
  Test the right lengths and growth bounds separately.
* A rejected hypothesis from review has its own controls.
  At d=2,V₂=X_u, put f=u+1. K(f,u+2) and K(f+2,u+2)
  agree through **2f** observations, although the first
  indices differ. Direct observations for u=1,…,6 all
  diverged at 2f+1. The proof now uses the next run.

The 168 lists passed 1,512 contractions, 1,512 K openings,
150 selected paths, 3,024 mixed products and 1,680 unary
openings. In 400 Q openings new constants appeared, and
574 K tests supplied a literal below the old size bound.
In 43 cases a Z rule introduced S above the Z growth
allowance. These failures of stronger hypotheses are
consistent with the separate bounds. Peak DAG size
was 16,878 with the 400,000 cap. These checks do not test
automaton closure or quantify over arbitrarily high pairs.

## A pure second y comb

Run `python3 experiments/sole_uniform/second_comb.py` for the
[proof without the position restriction](../../notes/2026-12-14-sole-uniform-second-comb.md).
The [output](../../results/sole-uniform-second-comb.json)
gives the source hashes and Python version. At u=1,2,3
take Y_u alone, and with each of the 48 mixed alternatives
through four leaves. Add ten longer controls for each u,
using (x^c y) x and (y^c x) y at c=2,3, including nesting
and equal positive rises. Counts include repeated cases.

* Check K through i=3,j=2, both E maxima, the actual
  K(i,u) and the indirect jump through E at k=u+2 when
  C>1. Check the nine contractions through proof depth
  96. An initial run at depth 32 was inconclusive at
  Y₃ with (x y) (x y). This is an increase of the
  search limit on the same test.
* Use K(29,31) as rigid parameter. At Q through index
  three, S,Z at 1,2,3 check unary supports, local safety,
  bounds and occurrences where the path to the first
  literal misses the parameter. Verify observed prefix
  counts at the d-spaced positions of the right child
  of Z.
* For each positive source of growth follow the actual
  sequence of child projections and stripping from Z_m
  to Z_{m+R} or Z_{m+C−1} as appropriate, also when
  only one of the two is largest. At matching maxima
  check both. Check the destination, lower intermediate
  Z indices, return parameters, sort obstructions and
  the two length bounds on the visited positions. The
  tests use short indices. The long-layer and periodic
  arguments are mathematical steps outside this run.

The 177 lists include 12 positive ties. All 1,593 root
contractions, 1,593 K openings, 21 indirect F paths,
1,770 unary openings and 1,062 prefix counts passed.
The 63 paths through C and 81 through R used 4,086
steps. There were 13,933 rigid subterms containing the
parameter with a different first literal, counting
distinct DAG nodes per letter. Peak DAG size was
186,298 with the same 400,000 cap. The proof uses the
[generalized finite comparison](../../notes/2026-12-14-sole-uniform-projection.md)
to accommodate these subterms.

## Arbitrary nesting of y y

Run `python3 experiments/sole_uniform/nested.py`. See the
[ordinary argument](../../notes/2026-12-14-sole-uniform-nested.md)
and the [versioned counts and hashes](../../results/sole-uniform-nested.json).
Take every tree v on two through five leaves with y y and
without x x. Use v alone, after x and after x x. For
p=2,3 and t=1,2 put y^p x and y^t y together in either
order in a single application w. Use w alone, with x y
after it, or after (x^u y) x for u=1,2, with or without
a final (y^{p+u} x) y. Include y (x y) alone and remove
duplicate lists.

* Test the nine contractions at proof depth 192, K
  openings through i=3,j=2 and Q through 3, S,Z at
  1,2,3. Check literal and numerical support, groups,
  second runs, safety on subterms of unary openings and
  mixed products, and whether the weight formula matches
  actual numerical swaps and decrements. Test both
  orders at j=1,2 and prefix counts 1 through 4.
  Require the selected Z literal on the rigid parameter
  K(29,31) even below the height threshold at positive
  rise. Compare both route tests by searching the DAG
  with and without permitting a diagonal first literal.
  The test counts syntactic edges, including prefixes.
* To reach large indices, use an additional evaluator
  keeping just the stack or the prefix count, parameter
  identity and new Z labels. It uses the proven support
  property of two-nonstack products. For m=H+1 and
  2H in the notation of §5 check the Z rule and both
  mixed orders at stacks 1,2,3. Include p=4 and u=3
  in the ranges of this evaluator.

The full tests passed on 497 letters, 8 positive ties,
4,473 contractions and as many K openings. Of 238
selected paths, 78 searches required permission for a
diagonal on the way. This checks the need to relax the
intermediate condition. The backward lower bound and
all unbounded quantifiers are ordinary proof steps.
Peak DAG size was 105,044. The high-index summary
passed on 545 letters, 1,090 Z and 6,540 mixed tests.

An earlier run without proof memoization reached depth
96 at x³(y y). A broader full run at depth 192 reached
the 400,000 DAG cap at u=3, p=3, t=2, low on the left,
with the final F source. Those interrupted checks are
UNKNOWN. The additional summary does not certify the
missing full DAGs. Initially that summary required a
source attaining the zero floor too. At V₂=y y, m=31
only Z₃₀ occurred. The recorded test requires attainment
only at positive rise, as in the proof.

## Both kinds of square

Run `python3 experiments/sole_uniform/both.py`. See the
[ordinary proof](../../notes/2026-12-14-sole-uniform-both.md)
and [output](../../results/sole-uniform-both.json).
For every tree v of two through five leaves with x x
take v alone and after x. Add twelve lists designed
to test the two rows, and two more lists with nested
squares. Remove duplicates. There is no random seed.

* Use a DAG evaluator with an explicit last-layer
  name. Test ordinary substitution against nine root
  contractions to proof depth 192. Check K(i,j) at
  i=1,2,3, j=0,1,2, including traces, both F runs,
  supports and small extra off-diagonal literals.
  Search for selected paths through syntax as in
  the previous section. This counts one edge to a
  U parameter. The d actual left choices are tested
  separately on unary and mixed roots. Check U,Q
  at 0 through 3, S,Z at 1 through 3 on K(41,43)
  and both mixed orders at positive stack indices
  through 3 and prefix counts 0 through 3.
* Separately use the high-index summary with
  H=8(h+d+3), n=H+2h+10. At U_n and Z_{n−1}
  compare the maximum labels predicted by each
  numerical record to the computed support,
  requiring the correct parameter for all high
  occurrences. Check both mixed orders with n
  prefixes at stacks 1,2,3. This evaluation uses
  the support property of the two-nonstack product.
  The recursion limit is 5,000, the DAG cap 400,000.
* Test the two complete exits for the all-ones
  example in §6 directly at i=2,3 for E and F, and
  both unary exits with index ≥2 for each tied
  letter. These are checks of the obstruction to
  either intermediate rectangle. No negative
  decision is inferred at a tie.

The 366 letters include all orders and five positive
ties. All 3,294 root comparisons, 3,294 K and 5,124
unary openings, 8,784 mixed products and 732 high
openings passed. There were 300 direct self-requests
and 292 K openings with extra small off-diagonal
literals. Peak DAG size was 14,470.

The old check excluding every extra off-diagonal
literal failed at K(2,1) for V₂=(x x) x. The review
also supplied a small weight increase at
V₂=(x x) (x (x x)), now tested explicitly. An
initial high-index test required **only** the maxima
of individual records. At V₂=(x y) (x x) and n=70
the opening of U₇₀ also had U₆₉ and other lower U.
The final test checks both attainment and the bound.
It saw additional lower high U in 20 tests.

## Simultaneous direct jumps

Run `python3 experiments/sole_uniform/direct.py`. See
[the proof](../../notes/2026-12-14-sole-uniform-direct.md)
and [output](../../results/sole-uniform-direct.json).
Test six tuples (C,A₀,R,G) from `cases`, all satisfying
the positive tie. Use each list of four records from
`both.jumps` in all orders satisfying e≥3, f≥4. Also
use the original list with x inserted first, x added
last, and x x added last.

* At i=4,5 and j=i+R−C evaluate both ground walks and
  both unary walks to their chosen targets. Verify the
  exact last stack observation of the initial F run,
  the two high unary observations with their offsets
  and the left lengths to the rigid parameter K(41,43).
  Compare the lengths of the children through actual
  openings. At short positions also project the
  remaining jump from U on the same parameter.
* At i=15,28,50 check every proposed position of a
  match on the two ground paths by the arithmetic of
  the compulsory zeros in long runs. This second part
  checks offsets without expanding those large DAGs.

For [the last-argument extension](../../notes/2026-12-14-sole-uniform-direct-last.md)
also take the tuple (3,1,1,−1) with V_d=y and
insert V₂=y, y y, x x in turn. In each case verify
that the high right child agrees exactly in the
length-d comparison and check the later positions
forcing a right return. All six such tests passed.

The 66 original and three additional letters passed
276 ground and 276 unary walks, 2,926 right length
checks and 32,148 ground offset checks. There were 24 shorter positions where the
remaining path from U reached the same target. Thus
the argument using parameter equality in §4 is
material. Peak DAG size was 38,392 out of 400,000.
The direct walk tests use small indices. They check
formulas for the large-index proof and do not test
separation at arbitrary parameters or proof ceilings.

## Numerical operators over nested jumps

Run `python3 experiments/sole_uniform/spacing.py`. See
[the proof](../../notes/2026-12-14-sole-uniform-spacing.md)
and [output](../../results/sole-uniform-spacing.json).
Use four positive ties with C>0, eight choices of
applications above their two maxima, and four orders
including both early slots. Add three exact forbidden
spacings, four nonnumerical operators and three C=0
examples. The tests recognize paths in each tree
from scratch and verify the predicted gate. They
replay the paths whenever the syntax permits, even
when the spacing or terminal test fails.

1. Compare the direct product evaluator at i=3,4
   to a variant delaying rigid layers on a nonstack
   right assignment. The delayed version constructs
   the ordinary body on demand for each visited
   layer. It uses the known layer decomposition of
   a two-nonstack product and of a positive stack
   on the left. Compare the selected direction,
   both children's outer tags, prefix counts and
   indices at each exposed position. The reference
   evaluator does not defer these layers.
2. Use the delayed evaluator at i=5,15,22. In
   both versions check the two endpoints and
   the predicted observations in large blocks on
   the ground and unary sides. Identify the unary
   parameter by the fresh literal K(53,59).
   This tests the decomposition on visited paths.
   It does not compare all deferred subtrees.

In 138 lists the gate passed 129, excluded three by
spacing, two by the C=0 restriction and four by syntax.
There were 67 second-position selections. At i=3,4
the two evaluators matched at 28,328 choices and
passed 544 ground and 544 unary paths. At the three
larger indices the delayed checks passed 816 paths of
each kind, including 492 large right turns. Peak DAG
sizes were 192,299 and 25,814 respectively.

An earlier eager trial at i=4,5 reached 400,000
nodes on the tuple (1,1,2,2) with two successive
large operators in both selections. This larger
eager run remains UNKNOWN. The delayed version
covers the selected paths at index 5 within the
same cap. No equality verdict follows merely from
a gate failing or from a path reaching its target.

## Forced direction words

Run `python3 experiments/sole_uniform/suffix.py`. See
[the proof](../../notes/2026-12-14-sole-uniform-suffix.md)
and [output](../../results/sole-uniform-suffix.json).
Use the preceding examples with C>0 and both
syntax selections, and 108 variants of the
example with a common list. For q=i−j=1,2,3,
R=1,2 and G=0 take V₂ with 0,1,2 large operators
and with or without an initial append. Form the
corresponding E chain in V₅, with an optional
extra large operator preceding the common
suffix. Also perturb the final spacing by one.

The delayed evaluator at i=5,15,22 checks
the actual endpoints, the absence of K
before the terminal after the source and the
choice at each unary step by literal comparison
of the left child to K(53,59). This literal test
does not check equality of arbitrary parameters.
When there is no allowed V₂ selection, stop at
the first K after F_i on the ground left walk,
with a limit of 5,000 steps. All such walks
reached the first literal within this limit.

Of 239 letters, 98 lack a V₂ selection, 69
have unequal lists and 72 have exact suffix
agreement. The list test adds 39 passing
cases to the previous test. All 846 pairs
of walks reached the prescribed terminals.
In the 432 comparisons with identical suffix
directions the inspected right children
differed by stack status in every case.
Peak DAG size was 46,497. These are bounded
controls on the paths, with the same product
definitions as in the spacing check.

The initial test inadvertently excluded the
starting K itself. The first sibling check
also required every V₅ to give a **prefixed**
nonstack at F. At q=2 without the extra
operator the result can be rigid. There
were 144 rigid siblings in total. The test
requires a positive prefix only at outer y,
which includes the example in the proof.

## Turns through arbitrary products

Run `python3 experiments/sole_uniform/turns.py`. See
[the test](../../notes/2026-12-14-sole-uniform-turns.md)
and [results](../../results/sole-uniform-turns.json).
Use all distinct lists from the spacing check and
the application pairs in `cases` on six ties,
including C=0. Three resulting lists leave the
numerical tie. The remaining 300 are tested at
i=16,24 with both ground and unary assignments.
The marked unary parameter is K(53,59).
Use the delayed evaluator from the spacing check.
A missing first K after 5,000 steps is UNKNOWN.

* For every distinct subtree in each list compare
  the two numerical prefix predictions with the
  products. At each predicted start check the
  literal or H endpoint on the ground, and the
  left argument and high right observation for
  unary products. At a high first coordinate and
  low positive second check the third compulsory
  zero and the shorter return separately.
* For every maximum occurrence replay the path.
  At each proper position after the entrance test
  both required runs by actual stack observations,
  or the two high unary observations using literal
  equality to the chosen parameter. For j>i test
  the exact later literal after d−1 left steps.
  This second check does not read the table.
  If a position survives, its selection must have
  been rejected. Surviving these observations
  gives no verdict on equality.

The 2,324 paths through V included 1,448 right
choices at star operators. Of 120,688 inspected
positions, 140 survived the observation checks.
All were on excluded choices. There were 576
third-zero and 576 shorter-return checks.
Of 254 passing letters, 118 had C>0 and lacked
a pair of selections under the earlier syntax
restriction. One had C=0. Rejections included
14 on the unselected branch, 26 at the terminal
and six on the path. Peak DAG size was 57,951.

The first replay used a raw right child when
the operator had zero prefixes. At i=16 with
operator (y x) y and operand (x y) x this
retained a prefix. The corrected test strips
on entry at that choice as required. No product
formula changed.

## Separate intermediate sets

Run `python3 experiments/sole_uniform/slices.py`. See
[the argument](../../notes/2026-12-14-sole-uniform-slices.md)
and [output](../../results/sole-uniform-slices.json).
Combine the preceding lists with five choices of
offsets, positive records in both orientations
at low t=1,2,3 and variants with separate or
shared slots as specified by `controls`.
Deduplicate exact lists. Of 391 lists, 11
leave the positive tie. On the remaining 380
the turn test passes 326. Allowing a single
part with X adds 46, and Y adds seven. The
one remaining case is the final three-slot
letter in §6. This classification only applies
to the specified tests.

At i=15,22 use the delayed evaluator to follow
every maximum positive record all the way to
K(1,v) or U_v on the original parameter K(53,59).
Inspect all proper root tags, count right choices
and test the second product at a mark on the
spine too. All 1,590 ground and 1,590 unary walks
passed. There were 752 decrements and 12 tests
of the spine record. The maximum observed number
of right choices was eight. Peak DAG size was
17,542. All walk checks include any left choices
needed to expose mixed products.

Separately use the eager evaluator for the
three tuples (1,1,1,1), (2,1,1,0), (0,1,1,2)
in three orders at i=6. In all 162 part tests
the direct literal supports gave precisely the
two indicators predicted by the numerical
records, including the overlapping part through
V₃. Peak DAG size was 37,271. The initial eager
run over all of `controls` at i=h+5 exceeded
400,000 nodes at the (1,1,1,1) tuple with
(y³ x) (y y) and (x² y) (x x) as the first
two tails. This case also exceeded the cap
at i=6. Those full-support tests remain UNKNOWN.
The delayed route checks do not require complete
support enumeration.

## Exceptional parameters in a single opening

Run `python3 experiments/sole_uniform/cancel.py`.
For the [fixed example](../../notes/2026-12-14-sole-uniform-cancel.md)
build each Z opening for p=2,…,5 eagerly.
The fresh marker K(403,409) is never exposed.
Scan all literal subterms before opening any
further name. For each k=0,…,p−2 check the
predicted pair for every bit string of length
through p−2−k. Independently search for
inequivalence of each two seed descendants
in a group by projecting to a different prefix
count. Stop at ten steps and report UNKNOWN
on failure. The seed descendants are ground
and do not use the marker.

All 42 predicted pairs in ten groups occurred.
All 156 comparisons gave unequal prefixes
by depth five. Counts include repeats across
different groups. Peak DAG size 102,302.
[Output](../../results/sole-uniform-cancel.json).
The unbounded result is a separate proof.

## The required slot

Run `python3 experiments/sole_uniform/slot.py`.
See the [last-visit proof](../../notes/2026-12-14-sole-uniform-slot.md)
and [output](../../results/sole-uniform-slot.json).
Extend the separate-sets sample with the
lists in `tails`, including the cancellation
example, shared slots in either order, an
extra low record and candidates for aligned
runs. Remove exact duplicates. Evaluate the
syntax test at i=17 and 29 and compare
outcomes. Of the original 380 ties the new
test adds the last one. The distinct extra
sample has 18 outside the tie, 315 previous
successes, 30 new successes and 28 unresolved
by these tests.

For all new ties and the earlier missing tie
use the delayed evaluator at i=17. Check
every allowed selection of the new test,
with one fixed positive decrement choice,
in both applications. Use K(53,59) as
the unary parameter. Inspect the actual
positions strictly between the source and
the record. Where the direct observations
of the earlier turn calculation permit a
competing root, replay the entire remaining
list of directions from that root. Compare
right observations, exclude further current
or later symbols before the end and require
the target literal. This replay does not call
the slot or mark tests. A surviving position
is inconclusive for equality.

There were 1,730 paths per application
and 180,457 inspected positions in total.
214 suffixes were replayed. Of these 167
differed at a right observation, 17 had
a different final root, six hit a forbidden
label and nine entered the marker. All 15
survivors came from rejected choices.
Peak DAG size 17,973. The calculation
does not check unbounded equivalence.

## Both children of a possible switch

Run `python3 experiments/sole_uniform/window.py` for
the [symbolic test](../../notes/2026-12-14-sole-uniform-window.md).
On the 392 deduplicated lists of `slot.tails`,
333 are outside the tie or pass the tests
preceding the slot test. The slot test adds
31, including the former missing letter.
Use depth six for the remaining 28. All pass
the symbolic comparison. A search with no
distinguishing path at that depth would be
UNKNOWN. The 20 choices with no candidate
are counted separately. Of the 54 compared
pairs, four are at E and 50 at F.

* On 30 pairs the immediate right observation
  differs. RLR works once and RLLR 19 times.
  There are four later-tag differences at L.
* The symbolic evaluator uses pairs of integers
  for indices and delays repeated layers. It
  tracks the permission for a comparison of
  later labels. The additional threshold for
  affine comparisons was at most 17. This
  supplements the earlier, larger thresholds.
* Replay every witness in the other evaluator
  at i=31 using actual projected moves and
  K(53,59) as the marker. This checks the
  observations on the paths. Peak DAG sizes
  were 269 symbolic and 19,498 concrete.
  [Output](../../results/sole-uniform-window.json).

Run `python3 experiments/sole_uniform/depth.py` for
the [depth family](../../notes/2026-12-14-sole-uniform-depth.md).
Use n=5,…,9 and both applications. Check the
unchanged offsets and the sole candidate.
No mismatch up to depth n−1 was found.
On each pair the specified longer path gave
a positive prefix against zero. The longest
path used 16 moves. Check the symbolic counts
and replay at i=100. The extra affine threshold
was at most 61. Peak DAG sizes were 335 and
29,844. [Output](../../results/sole-uniform-depth.json).
The proof of agreement for all shorter paths
is separate from the finite search.

## One letter and two equal differences

Run `python3 experiments/sole_uniform/mirror.py`.
Use the [fixed letter](../../notes/2026-12-14-sole-uniform-mirror.md)
in both applications. The two F selections
give the same candidate. The symbolic test
through depth 16 does not find a disagreement.
This alone is inconclusive. At i=16,31,61
the longer paths from the specified position
give the required differing zero observation
or the formal parameter against a product
whose right child carries i−2 prefixes of
that parameter. The latter is a necessary
test. The argument excluding such a return
at large stages is separate.

For the [distances](../../notes/2026-12-14-sole-uniform-metric.md)
compare both exhibited paths from each
source to both targets at those same three
indices. There are 24 path witnesses and
each is checked at both costs. Also use
uniform-cost search through all actual
child choices, with no rank or layer
pruning. In the [output](../../results/sole-uniform-mirror.json)
the key gives i, the application and τ,
and each entry lists first E then F with
the X,Y distances in order. Use i=4,6
with both costs plus i=7 on the ground
at both costs and in unary with τ=1.
All 44 distances agreed. These are small
checks outside the theorem's sufficient
range. The uniform-cost search settled
140,098 vertices in total. The largest
search DAG had 94,878 nodes. Crossing
400,000 concrete nodes or 200,000 symbolic
nodes would give UNKNOWN. The marker for
the inert argument is K(293,291).

## Specializing a symbolic stack

Run `python3 experiments/sole_uniform/lift.py` for
the [ground reflection argument](../../notes/2026-12-14-sole-uniform-lift.md).
Use the seven fixed lists in `letters()`,
including the fixed mirror example. The
symbolic products use explicit layers,
two kinds of stacks and the raw name R.
Compare with the separate eager product
recursions of `Both` at N=2,3. The evaluators
share node conventions, the A* evaluator
and the designated square test. The map
on R uses the eager high product.

* Check every ordered pair of the 15
  listed values at multiplication and
  at A*, including high indices on
  either side. Test commutation by
  literal equality of the resulting DAG
  nodes. In 3,150 pairs both checks pass.
  Compare 504 nonraw openings literally,
  counting repeated K cases. The 210 raw
  decrements require agreement after
  exposing the specialized roots.
* For the [decoding](../../notes/2026-12-14-sole-uniform-decode.md)
  check all four cases after d−1 choices
  from A*(r,v) on a raw r. For n₀ we
  require r itself, for high and positive
  ordinary stacks the predicted raw
  arrivals, and for nonstacks the parameters,
  the last right sort and the exact
  distance dp in the other child. There
  are 3,567 such checks. For the 231 raw
  inputs also check the first arrival
  test in the zero versus high argument.
  At V₂=x, V₃=y include a high offset of
  19 and a nonstack with 21 prefixes.

A concrete DAG reaching 400,000 nodes
or a search beyond the 2,000 inspected
left positions would be inconclusive.
The largest DAGs had 70,277 ordinary
and 38,467 symbolic nodes. The checks
are small product and path controls.
They do not test the asymptotic bound
or lift arbitrary common reducts.
[Output](../../results/sole-uniform-lift.json).

## Specializing a high nonstack

Run `python3 experiments/sole_uniform/unary_lift.py`.
The seven lists from the previous check
use N=2,3. This time the symbolic marker
has no stack index and the parameter in
the eager calculation contains an S of
index N+2. The 14 operands include ordinary
prefixes, two markers and the new raw
and zero-layer forms. The loop compares
2,744 products and as many layers, 588
ordinary or W openings, 392 raw decreases
after exposure and 28 square openings.
Node conventions, ordinary layer traversal
and the use of an eager product for Φ(R)
are shared with the previous check.

A second loop on the ordinary products
reads all intermediate counts through N−2
and the last two positions of the right
delays. It checks both positive-stack
distances from u, as well as the last
predecessor for the positive prefix case.
Include N=6 at V₂=x, V₃=y. There are
208 intermediate counts, 15 zero,
45 positive and 60 nonstack cases.
The largest ordinary DAGs had 66,508
nodes at specialization and 7,587 on
the paths. The 400,000 node cap would
give UNKNOWN. These are finite checks
of the formulas in the [ordinary proof](../../notes/2026-12-14-sole-uniform-unary-equal.md).
They do not test the eventual threshold
or arbitrary equality.
[Output](../../results/sole-uniform-unary-lift.json).

## Moving to the next unary index

Run `python3 experiments/sole_uniform/per_letter.py`
for the [per-letter argument](../../notes/2026-12-14-sole-uniform-per-letter.md).
Use the same seven lists as for symbolic
stacks. Treat K(101,103) as z and forbid
**all** K openings in the checker. Compare
the image under z ↦ σz before and after
each product and A* evaluation on the
16 operands in the script. Check shifted
U,S,Q,Z equations on three parameters.
Include the explicit J and label index
checks for U,Z on z. Check both lengths
to the parameter directly at j=2,3 and
their successors on two rigid arguments.

The initial depth 96 search was
inconclusive on the mirror list. The
final checker uses a stack for building
finite proofs. Each solved pair has
a height from identity, congruence or
matching J exposures of two roots.
A cycle, 200,000 pending and solved
pairs or a DAG of 400,000 nodes would
give UNKNOWN. No true answer is inferred
from revisiting an active pair.

There were 3,584 product or layer checks
including 326 nonliteral pairs, 210
equations, 35 explicit label presentations
and 112 parameter paths with 232 steps.
The largest proof height was 863. The
largest pair table had 16,592 entries and
the largest DAG 86,309 nodes. These are
checks on small terms using the existing
products and a separate shift and proof
traversal. They give no verdict on the
eventual number of positive answers.
[Output](../../results/sole-uniform-per-letter.json).

## Ground support and the last positive delay

Run `python3 experiments/sole_uniform/advice.py`
for the [ground replacement argument](../../notes/2026-12-14-sole-uniform-ground-prune.md).
Use the seven lists in lift.py. On each
use N=max(3,h+1), h at least one.
Specialize symbolic offsets 0 to 3.
Inspect K support directly with a cut
at N+1 to cover both edges of the
symbolic smallness bounds, including
the extra unit for R on a positive
small stack. This tests the support
formula alone, without the larger gap
needed in the theorem. Also check the
final mixed delays on K(1,0) at N=3,4
with prefix counts 0,1,2,3. Locate
the last Q, the initial nonstack segment
and the later H start by walking.

The first trial hit the 400,000 node
cap in an opening at the mirror letter.
That run is UNKNOWN. For the recorded
run limit nonstack support examples and
paired opening checks to N+c≤5, keeping
all stack support and delay checks.
The direct support traversal agreed on
125 accepted and 71 rejected examples.
There were 76 opening checks and 56 last
steps, with 132 initial nonstack checks
and 14 versus 28 observations at the
two positive cases. The largest DAG
had 8,547 nodes. These are bounded
checks of the formulas using the same
product implementation. They do not
decide the symbolic questions.
[Output](../../results/sole-uniform-advice.json).

## A ground walk with one layer removed

Run `python3 experiments/sole_uniform/ground_pump.py`.
See [the tail and Q arguments](../../notes/2026-12-14-sole-uniform-lower.md).
For the seven lists in lift.py, N=3,4,
take the three stack inputs 0,1,N
and K(1,0) with 0,1,2 prefixes.
Compare the direct delay omitting the
outer layer with d left choices and
read the positive blocks. For each Q
index from 1 to N compare the right
path on K(1,0) and U₁(K(1,0)) against
the expected H and its complete blocks.

The checks covered 84 terminals, 42
U parameters, 180 residuals and 396
zero-free observations. There were 98
Q paths with 704 observations and
42 checks of the following block.
Largest DAG 20,956 nodes, cap
400,000. These are finite controls
using the earlier evaluator. They
do not decide a success set or test
the eventual separation threshold.
[Output](../../results/sole-uniform-ground-pump.json).

## Two ceilings in unary comparisons

Run `python3 experiments/sole_uniform/unary_pump.py`
for [the separate ceiling](../../notes/2026-12-14-sole-uniform-passive.md).
Use the same seven letters. Specialize
at floors 3 and 2 with ordinary
ceilings 4 and 3 respectively and
separate ceiling 1. Take offsets 0,1,2
and the nine operands in the script.
These include active and inactive
markers and two ordinary requests whose
index does **not** move under substitution.

There were 28 active and 14 inactive
W tests and 42 checks of the last Z in
the body, including when W is inactive.
There were 14 inactive zero requests.
For the 182 other symbolic children
test the ordinary label bounds, then
compare both exposures in the two
specializations, 364 comparisons.
There were 322 checks of the projected
endpoint in the ordinary nonstack case.
The root checker enforces the ceilings.
The intermediate `walk` operations
test the actual endpoint formulas
independently of activation. The two
unchanged ordinary indices on each
letter gave 14 examples where lowering
the prefix alone does not transfer
an opening. Largest ground DAG 129,394
nodes, symbolic 937, cap 400,000.
Finite tests only, using the existing
products and separate scans of literal
support. They do not test induction
on all comparisons or compute the
threshold of a particular input.
[Output](../../results/sole-uniform-unary-pump.json).

## Two slots including the double prefix

Run `python3 experiments/sole_uniform/two.py`
for the [two-slot proof](../../notes/2026-12-14-sole-uniform-two.md).
The symbolic products now return two
prefixes at n₁ on n₀ and use the special
D₀ opening. Use every V with two or
three leaves and two explicit larger
positive ties, 22 trees. At floor 3
compare six by six products and layers
per tree for each specialization.
There were 792 pairs per specialization,
22 prefixed I cases and 242 rigid I
cases. Test F at indices 2,3,4 by
actual walking. The last stack entry
was lost in all 66 runs and all 66
second starts agreed. There were 198
positive transitions and 352 intermediate
unary observations. Largest DAG 6,609
nodes, cap 400,000. The two tuples
(C,A₀,R,G) were (1,1,1,1) and
(2,1,1,0). The checks test local
formulas using the previous evaluators.
They do not implement comparison on
all words. [Output](../../results/sole-uniform-two.json).

## A single layer for both sorts of argument

Run `python3 experiments/sole_uniform/layer.py`
for [the last two slots](../../notes/2026-12-14-sole-uniform-layer.md).
Seven explicit lists of earlier slots
times two orders. There are four cases
of length four, eight of length five and
two of length six. On the six inputs
n₀,n₁,n₂,z,σz,σ²z test each pair.
Replacing one B down the right of the
saturated product agrees with evaluating
the contraction in all 504 cases.
Compare translation of every ordinary
product in those bodies with the compiled
product, opening C where appropriate,
and check S separately at designated
bottom squares. Check the left paths
of all 126 U cases.

Add h₀,h₁,R(h₁),J(R(h₁),z),σ³⁴R(h₁)
and B(z,h₁). In both specializations
at floor 32 compare the 12 by 12
products and body openings with direct
evaluation. In the prefix case use
B(n₁,J(z,σ³⁶z)) as parameter. Check
both projections, the level bounds,
168 list traces per specialization
and the preceding argument when R is
on the left. Peak 20,930 distinct nodes
in a single case. There is no random
sampling or proof search. As a negative
control at d=4,V₁=y,V₂=x, both orders
miss the penultimate argument at n₀,n₀.
These checks test local identities
and some counts, leaving general
retention to the proof.
[Output](../../results/sole-uniform-layer.json).

## All leaf lists and the two periodic cases

Run `python3 experiments/sole_uniform/leaves.py`.
It compares [the direct test](../../notes/2026-12-14-sole-uniform-leaves-bounded.md)
with a traversal of the actual terms
in layer.py. Use all 504 lists of
length three through eight and nine
explicit mixed lists. Evaluate both
orientations of a high stack or
prefix opposite zero at h+2 and h+6.
All 4,104 index maxima agree. At every
three-slot leaf list a compiled C
root really occurs at two zeros.
Eight mixed lists pass. The negative
control gives an index one too large.

For each [periodic letter](../../notes/2026-12-14-sole-uniform-leaves-period.md)
test 42² layers against the product
of the square and the last argument.
Include Ω, six stacks and five counts
on seven rigid seeds. The affirmative
check recursively compares the two
exposures until literal matches.
Test 12 odd cycles per letter. On
the same seven seeds read the nine
delays at counts zero through eight.
For each distinct pair of counts
find a differing observation by
breadth-first traversal, failing
the check if 2,000 seen pairs do
not suffice. There were 252 witnesses
per letter. Maximum depths were
17 for x and 1 for y. The T₁
example at counts 1,2 for x needed
depth 5. The y test also separates
56 S roots from the putative trim.
These are local checks. The experiment
uses no decision oracle for arbitrary
parameters and does not implement
the full trimming operation.
[Output](../../results/sole-uniform-leaves.json).

## Repetitions at the end

Run `python3 experiments/sole_uniform/repeat.py`.
Use both slot orders with 1 through 10
copies of the final argument. For each
specialization at floor 48 compare
actual openings of two spines at all
49 pairs of seven values. Check all
slot depths on the original B, its
opening and its specialization. Then
put R under 1 through s applications.
In U use a parameter with copies of n₇
on its left path. At each of 90 proper
depths an unguarded P_s returns n₇.
P_t at the first R gives the start
of a list instead. Check it against
47 required earlier observations per
case. There are 55 G cases returning
zero and 75 list recoveries. These
are checks of literal paths only.
[Output](../../results/sole-uniform-repeat.json).

## A prefix before the mixed leaf list

Run `python3 experiments/sole_uniform/prefixed.py`.
Take all 30 right combs of one to
four leaves for V₁, six V₂ including
both leaves and both squares, both
orders and one through three copies.
Use seven values, all pairs and both
specializations at floor 12 to check
the opening identities for 1,080
letters. This floor tests commutation
only. If the first two products
give a prefix, check the revised
projection and construct the only
possible opposing operands for a
mixed match. At an ordinary-shape
opponent search for a differing
observation between the required
left children, using the full
ordinary exposures after specialization.
There were 3,600 such tests. Each
gave a witness at depth at most 4.
The bounds were depth 24 and 256
seen pairs per test. The remaining
1,008 candidates also had a prefix.
The checks do not compute the
predicate on classes.
[Output](../../results/sole-uniform-prefixed.json).

## Just one earlier slot

Run `python3 experiments/sole_uniform/leading.py`.
Use all 72 trees of three and four
leaves with a nonleaf operator and
eight larger examples. Take both
orders with s=1,2,3. Test openings
at all pairs of eight inputs in
both specializations, floor 16 for
the product identity. For final y
check right counts from 0 to 6. At
each possible shorter count use the
forced alternative first input and
compare the necessary stripped terms
when that count applies. For final x
compare the required heads against
the forced nonstack operand at zero
and positive stacks. In all 14,124
tests a differing observation was
found by depth four. The limits were
depth 24 and 256 seen pairs. On
9,600 positive stacks check four
more successive openings to recover
the same stack repeatedly. These
checks exercise local consequences
of [the decision](../../notes/2026-12-14-sole-uniform-leading.md).
They do not test arbitrary equality
or global proof bounds.
[Output](../../results/sole-uniform-leading.json).

## Overlap before arbitrary slots

Run `python3 experiments/sole_uniform/overlap.py`.
Use the [position tests](../../notes/2026-12-14-sole-uniform-overlap-positions.md)
on all 29,524 strings of length one
through ten over x,y and a hole,
starting with a hole at position zero.
Check all 16 sets of paired labels
by attempting all assignments of
two colors to the four arguments.
For 722 passing strings the search
examines the first possible B at
each relevant depth, including 1,444
changes of target, 970 possible
earlier stops and 3,814 later ones.
No proof search is used. The first
shortest passing string in that
enumeration is .xyxyxxy.

Check the example family up to
50 trailing slots. For one through
five use three explicit application
trees in rotation and a fixed
five-slot initial part. At all pairs
of seven values in both specializations
at floor 24, check commutation of the
openings and all leaf observations.
Inspect every computed trailing slot
for prefix bodies, counting distinct
subterms within that slot. Each of
4,842 high prefix bodies occurs in
one input. The last slot differs
literally from both inputs in all
490 openings. The floor tests local
identities only.
[Output](../../results/sole-uniform-overlap.json).

## Branch observations with no direct leaf

Run `python3 experiments/sole_uniform/branches.py` for
the [path test](../../notes/2026-12-14-sole-uniform-branches-paths.md).
Four fixed pairs of trailing count
and minimum right choices are
(0,2), (1,2), (0,3), (2,4).
Use a short deterministic placement
with a cap of 100 on the trial left
run, assemble actual trees and
check the observations from the
trees alone for the desired primary
paths. In each case the same pair
fails if the root loses the required
left depth and also for at least
one single deletion outside that
pair. Test all pairs of six values
at floor 16 in both specializations.
These 288 openings give 20,160
comparisons of visible leaves before
and after specialization. The
[output](../../results/sole-uniform-branches.json)
includes all addresses in the first
tree. The short placement is tested
only in these four examples.

Run `python3 experiments/sole_uniform/branch_growth.py`
for the [changed initial part](../../notes/2026-12-14-sole-uniform-branches-family.md#3-equal-growth-in-all-four-evaluations).
Use all four trees, the four
orientations with zero and levels
h+2,h+11 for h the new height.
Compute the maximum new index by
actual term traversal and the
separate arithmetic calculation.
Every rise is one. The same paths
give another 2,240 comparisons.
[Output](../../results/sole-uniform-branch-growth.json).
The observations are literal.
Neither computation decides equality
of arbitrary words.

## Short bodies and equal final leaves

Run `python3 experiments/sole_uniform/brief.py`
for [the short table](../../notes/2026-12-14-sole-uniform-brief-counts.md).
Enumerate one slot or two with two
through five slot leaves in total,
all binary shapes and all x,y labels.
Keep the 1,005 cases in the table.
Compare the numerical test at J₀
and J₀+7 on both assignments and
both sorts of high argument. Check
its success separately on every
tree without a mixed bottom.

For each retained letter construct
actual named products and check
the sort and count in equation (1)
for 1≤i≤4, 0≤j≤4. Follow U paths
to the parameter for 0≤i,p≤2
including C and S calls. Construct
C and the square right sides at
1≤p≤2, 0≤j≤2, checking weights
and literal square agreement. The
square check repeats for each j.
This is a control on the equations,
without any equality oracle or
assumption that the bounded test
passes. See [output](../../results/sole-uniform-brief.json)
and the [separate Lean check](../../reviews/sole-uniform-brief.md#lean).

## Periodic cores with equal leaves

Run `python3 experiments/sole_uniform/double.py`
for the [stream argument](../../notes/2026-12-14-sole-uniform-double.md).
Take all 60 combinations of binary
chains of length zero through three
and choices of α,w. At every phase
use nine rigid bases, including an
inert parameter, E and its opening,
combinations by J and two designated
squares. Use counts k=0,1,2. For
α=x,w=y ending in a chain x, add
three arguments made to force the
inner deletion with h=0,1,2.
Check that the uncorrected expression
differs in all 93 such constructions.

Compare the proposed template against
applying each operator in order,
with the ordinary stream test at
**every** stream application. Check
the stream law, two successive
deletions at zero, E paths, marked
lengths and the all-y formula for
the right path to a positive prefix.
The latter has a cap of 500 steps.
The comparisons project exposed
children until literal agreement or
an exposed disagreement. Nontermination
or exhaustion of the cap would give
no verdict. These checks use no
stack operands, so only E and S
need openings here. They are not a
general equality algorithm.
See [output](../../results/sole-uniform-double.json).

## One-slot jumps with the same maximum

Run `python3 experiments/sole_uniform/jumps.py` for
[the mixed grammar](../../notes/2026-12-14-sole-uniform-jumps.md).
Take every grammar tree with zero
through three steps above cores,
counted over the whole tree. Give
each core any exponent from 1,2,4.
At 2h+11 and 2h+16 in the notation
of the proof, trace both assignments.
In this path calculation a nonempty
D on a nonstack retains only its
left path to the stripped input.
A U call on the route charges its
specified number of left choices.
Hence no claim is made to check
the discarded branches of D and U
or actual shortest distances.

Require exactly the multiset of
jumps read off the original grammar
in each path tree. Count all maximal
occurrences and record the longest
such path used. Check stack sorts
and counts in the contraction through
i=3, j=3 with i positive. See
[output](../../results/sole-uniform-jumps.json).

## First returns for arbitrary slots

The [two tables](../../notes/2026-12-14-sole-uniform-exits.md)
are implemented in `exits.py`. In
Python with that directory on the
import path, use

```python
from exits import Body, tie
v = (("x", "x"), ("x", "y"))
ground, unary = Body((v,)).tables()
passed = not tie(ground) and not tie(unary)
```

Supply a tuple of slots, each a
leaf "x" or "y" or a pair of
subtrees. Body requires both types
of bottom and first slot different
from x. Other letters in the family
have separate decisions. The code
computes the test, leaving the actual
word procedure to the proof.

Run `python3 experiments/sole_uniform/first_returns.py`
and `python3 experiments/sole_uniform/return_tails.py`
from the repository root. The first
uses all applicable A through six
leaves, plus 81 combinations of four
exponents (1 through 3) on the two
orientations of the two basic forms,
18 two-core applications and 36
four-slot cases. It compares the
prescribed tables to those at J₀+17
and to a separate first-return search.
The second tests ordered pairs
from a fixed set of cores, powers
and bottom pairs. See the generators
for the exact bounds. Counts are
per trial, including possible
repetitions between generators.

The separate search collects calls
during shape evaluation, including
every individual layer of a U.
Two nonstacks emit at most S names,
which cannot return, so those interior
trees are omitted. Start at 3h+15
and follow the graph to first marked
vertices. Inactive search branches
below 2h+9 are discarded using only
the elementary bounds outside the
two marked families. In the unary
search a ground name is also low.
The formal tables and the search
share the short count table, shape
conventions and boundary indexing.
The search does not use the formulas
for maximum returns. Its largest
permitted graph has 20,000 names.
Exhaustion would give no answer.
See [first output](../../results/sole-uniform-exits.json)
and [second output](../../results/sole-uniform-return-tails.json).
The second covers all nine mixed
bottom patterns, with bits in
xx, xy, yx, yy order.

## Addresses of the shared target

Run `python3 experiments/sole_uniform/address.py`.
The [output](../../results/sole-uniform-address.json)
records counts on the simultaneous
ties of the first sample above, then
two sets of 336 trials. Those permute
the four E,T terms and use every
bracketing and partition into slots,
with exponents (1,1,1,1) and (2,3,1,2)
in the notation of [the test](../../notes/2026-12-14-sole-uniform-address.md).
Trials in separate sets may overlap.

At f=4B and 4B+13 the test builds
words by marking the two syntactic
patterns. Compare these sets against
a traversal of reduced product trees.
The traversal identifies the target
by its name, keeps the full left
spine needed at each delay and
drops alternative copies. This
checks the address arithmetic,
assuming the proof that the dropped
copies cannot improve a minimum.
It shares the short counts and the
earlier test of which tables tie.
Four small assertions include
partial covers and different sets
with the same cost. These checks
do not compute a stabilized cutoff
or test conversion of words. A
residual means the comparison of
the two sets is inconclusive.

## Using both columns

Run `python3 experiments/sole_uniform/pair.py`.
See [output](../../results/sole-uniform-pair.json),
[the procedure](../../notes/2026-12-14-sole-uniform-pair.md)
and [the four blocks](../../notes/2026-12-14-sole-uniform-pair-blocks.md).

* Use the 672 arrangements above at
  f=4B+7. Check both columns in both
  passes. Count trials surviving the
  right-count test plus four final
  choices and repeat at five choices.
  The calculation with arbitrary
  exponents uses a separate proof.
* In variants use seven possible
  first-column origins per orientation
  and two placements. These include
  jumps via a high diagonal, via
  positive U,C, and via a positive
  pair with one small index.
  At f=B+7 for each tied pass compare
  the two first-column address sets
  with a shortest-path search in
  [pair_graph.py](pair_graph.py).
  It retains each call on a product
  tree, with the same reduction to
  left spines in two-nonstack delays
  and the same short count and
  boundary conventions. It uses
  elementary weight pruning and
  omits all other marked vertices.
  It does not use the score table,
  forced chain or selected calls of
  the two calculations. The cap
  of 20,000 names per search would
  give no answer if reached.
* For each ground source also try
  stopping the forced chain at
  t−h−3. Count the availability of
  routes terminating earlier (short),
  using the stop (long), or both
  (mixed). When both sources always
  use that stop, check that dropping
  the common remainder gives the
  same outcome.
* Check both matches in the last
  example of the procedure at 4B+7.

These computations concern projection
addresses. They do not compute final
cutoffs for words.

## Siblings on a minimum word

Run `python3 experiments/sole_uniform/sibling.py`.
See [output](../../results/sole-uniform-sibling.json)
and [the extra tests](../../notes/2026-12-14-sole-uniform-sibling.md).
The script tries the four remaining
unary matches from the variants
above at f=23. It also uses 84
arrangements with two L blocks
at f=18, varying the first two
slots and the intervening slots
over the finite lists in main.

Compare the minimum addresses
with the earlier position code.
If the words alone still match,
try right shapes and then the
truncated distances of both
children. This uses the sufficient
test of a missing suffix. The
whole translate test and the
separate period argument are
not used. Compare the fast rule
for the right child with evaluation
of every layer, including when
computing the remaining cost along
the long spine. Also vary counts,
stack inputs and finite or infinite
input costs separately. The two
methods share the single product
cost table. INF uses a first count
of a billion, above every path
considered here. The tests use
fixed indices. They do not run
the eventual residue calculation.

## A second slot x

Run `python3 experiments/sole_uniform/second_run.py`.
See [output](../../results/sole-uniform-second-run.json)
and [proof](../../notes/2026-12-14-sole-uniform-second-run.md).
Enumerate first slots through four
leaves apart from x and add eight
longer expressions listed in main.
Use d=3,4,5 with the indicated
tail in each case. Take f=2h+16
and m−f=−2,0,2. No random seed.
These choices exercise projections
even when the indices would not be
used for an actual tie.

Evaluate delayed products in both
passes. Check the ground walks at
every shift from zero through df.
Compare at most d(max(m,f)+2h+8)
left observations at each shift
and, if needed, a further stream
of that length from the right
child at position d−2. Inconclusive
comparisons fail the check. At the
unary assignment use one inert
argument and follow the chosen
path in the first slot where x
occurs. Check the bound on right
choices and the actual high prefix
or free name on that argument.
These controls do not test arbitrary
parameters or establish a cutoff.

## Last layer of a high action

Run `python3 experiments/sole_uniform/terminal.py`.
See [output](../../results/sole-uniform-terminal.json)
and [cancellation](../../notes/2026-12-14-sole-uniform-terminal.md).
Use d=3 with second slot x, third
slot y y and first slot a nonleaf
containing x through four leaves,
plus the four longer examples in
main. Use level 17 for both types
of high first argument. Compare
the resulting layers on unordered
pairs from stacks 0,1,2,5,16,17,18
and prefixes 0,1,2,4,15 on each
of two bases, an inert constant
or the layer on two zero stacks.
Use the same base when comparing
prefixes. Count each stack pair
only once per first slot and pass.

Use literal full products with one
B per layer, independent of the
path and period formulas. Expand
a B only for a needed J exposure.
Check up to 2,000 distinct pairs
in breadth-first order. If that
limit is reached, also inspect the
first 160 positions on the left
path and their right children.
Only a mismatch of stack, prefix
count or inert head gives separation.
An exhausted search is unknown.
The sample does not establish the
general theorem or its threshold.

## An earlier x with final y

From the repository root run

```sh
python3 experiments/sole_uniform/spaced.py
```

[Source](spaced.py) · [output](../../results/sole-uniform-spaced.json)
· [theorem](../../notes/2026-12-14-sole-uniform-spaced.md)
· [review](../../reviews/sole-uniform-spaced.md).

Use every first slot with one through
four leaves other than x, and both
halves l,r of special(1,1,1,1) and
their application. For each take
the five tails in the script, with
first literal x at positions two
through five and one tail with two
occurrences. The first-return tables
label the sample. No random choices.

Take m=2 height(A)+15 with
leaf height zero. Compare actual
projections to the required values
using both the delayed calculation
of [second_run.py](second_run.py)
and the whole unnamed B products
of [layer.py](layer.py). They share
the syntax traversal, interned nodes
and prefix operations. The two
calculations use different products
and opening rules. Take the end to
be stack 0, 1 or m+2, an inert z
or a prefix of length m+2 on the
rigid r=J(z,σ^{m+1}z). Check
the ground and unary ends, every
complete ground block including
the last zero and first positive
observation, every unary observation
from 0 to m−2 and the first product
of U_m. Counts include both
calculations. This checks bounded
observations only. It does not run
either decision cutoff.

## Hidden occurrences with final y

From the repository root run

```sh
python3 experiments/sole_uniform/final_y.py
```

[Source](final_y.py) · [output](../../results/sole-uniform-final-y.json)
· [proof](../../notes/2026-12-14-sole-uniform-final-y.md)
· [review](../../reviews/sole-uniform-final-y.md).

Use all first slots with two to
four leaves and at least one
eligible x, followed by y, x y,
y. Add the three placements in
the script of y x, x x, either
half of special(1,1,1,1), and
their combined example, each with
zero to four further y arguments.
Remove duplicates. No random seed.

Test blocks i=1,3,7 in lists
of i+10 layers ending at n₀.
In the unary case use an inert
base. Use the two product
calculations described for
[the earlier test](#an-earlier-x-with-final-y).
Select all minimum left costs
inside slots from syntax. Predict
the path to each x, including
the rights required to cross an
operator, and follow it on the
actual exposed terms. Separately
branch on both exposed children
from every slot through depth
six and left cost ρ, stopping
at the observed sort or the
inert base. Require each such
hit to give the same index and
cost ρ. A lack of such hits
within six is inconclusive on
longer paths. Counts cover both
presentations. No decision cutoff
is executed.

## Zero in a third application

From the repository root run

```sh
python3 experiments/sole_uniform/third.py
```

[Source](third.py) · [output](../../results/sole-uniform-third.json)
· [proof](../../notes/2026-12-14-sole-uniform-third.md)
· [review](../../reviews/sole-uniform-third.md).

Use V₁=y^s y for s=0,…,5,
y^s x for s=1,…,5 and the
two controls in the code. For
V₂ use four placements of the
two halves of special(i,i,i,i),
i=1,2,4. Set V₃=y. Use either
a stack or a prefix at level 9
or 19. The two prefix bases
are an inert z and J(z,σ³z).
There is no random choice.

Using both the delayed names
with ground limits 100 and
the whole products as in
[the earlier comparison](#an-earlier-x-with-final-y),
check the predicted direct
or second right return to
zero. In the pure y case
check the starting parameter
and twelve successive equations
of the right orbit. In the whole
products independently compare
each exceptional layer to its
only possible nonzero match,
substituting its initial right
child as the new operand. Use
[terminal.py](terminal.py)
with 1,200 distinct pairs and
a fallback left walk of up to
160 choices. A missing mismatch
is UNKNOWN. The small samples
test the formulas below the
theorem's sufficient bounds.

## Two slots and positive orbits

From the repository root run

```sh
python3 experiments/sole_uniform/duo.py
python3 experiments/sole_uniform/duo_paths.py
```

[Probes](duo.py) · [output](../../results/sole-uniform-duo.json)
· [address search](duo_paths.py) · [replay](../../results/sole-uniform-duo-paths.json)
· [proof](../../notes/2026-12-14-sole-uniform-duo.md)
· [review](../../reviews/sole-uniform-duo.md).

Use both orders of the halves of
special(e,e,e,e), e=1,2,3, with
the wrappers in cases(), deleting
duplicates. Use V followed by y.
For i=11,18 compare the delayed
names of second_run with the
whole products of spaced. There
is no random seed.

* Read n_i from the two mixed
  assignments by all cheapest
  placements, fixing the first
  cheapest y path for a hidden x.
  Use the block i of H_{i+13}(n₀)
  for x. Branch after F at both
  positions to depth eight through
  the computed left cost. Count
  hits of n₁ separately. Check
  the positive orbit after each
  of the first eleven rights.
* At first argument n_i, σ^i z
  or σ^i J(z,σ^{i+1} z) test
  the six stack ends of indices
  0,1,2,i−1,i,i+1 against each
  other. Compare each also with
  its only possible rigid match,
  the right child substituted
  for the end. z is inert.
  The first script uses the whole
  products and terminal.compare
  with 1,000 pairs and a left
  walk through 160. Missing
  witnesses count as UNKNOWN.
* The second script searches on
  delayed names, using right orbits
  then paths towards the first x,
  with a fallback of 8,000 pairs
  and 180 left choices per walk.
  Replay every witness on whole
  products. Require the **first**
  difference in observed sort
  or count at the same address.
  Hash the newline-terminated
  L,F words in loop order.
  UNKNOWN would still be
  inconclusive. All checks are
  bounded and use indices below
  the sufficient thresholds.

## Two right choices

From the repository root run

```sh
python3 experiments/sole_uniform/wrap.py
```

[Source](wrap.py) · [output](../../results/sole-uniform-wrap.json)
· [proof](../../notes/2026-12-14-sole-uniform-wrap.md)
· [review](../../reviews/sole-uniform-wrap.md).

Take both orders of the halves
of special(e,e,e,e) at e=1,2,4.
For cases satisfying (2), use
the three placements in instances()
with zero through two extra y
arguments, the two B choices
and four alternatives for t.
Remove duplicates. Also take the
six paired cases of part 2 §3.
No random seed. Use delayed
products with ground limits 500
and whole products.

* For i=1,3,7 in unpaired cases
  check the actual ends after
  2(i+9) right choices at stack
  and prefix delays of i+9 layers.
  Read block i with every minimum
  path and separately branch over
  exposed children to depth six
  through the minimum cost, as
  in the literal final y test.
* At index i+30 build an E or U
  opening and use its right child
  as an adversarial input to
  the competing layer. Include
  level i, low U₀ and a rigid
  first argument with one more
  layer on the right. Test all
  spine positions by FF, then
  L^t F and L^d if needed.
  Compare the actual sorts,
  inert leaf and counts, stopping
  at the first difference.
  Missing witnesses are UNKNOWN.
* In paired cases use i=4,17,63.
  Require **literal identity**
  with the opening at the first
  product of the last layer
  and also inside a low U₀
  in the unary test. All actual
  children are obtained from the
  product implementations.
  No asymptotic cutoff is run.
