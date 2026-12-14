# A uniform cut before the two increases meet

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [route](2026-12-14-sole-uniform-route.md) · ordinary proof for review

## Statement

Take one letter

    P x y = x (y x x V₃ … V_d),     d ≥ 3.

Every tail is an application tree on x,y without a subtree x x or y y.
Write y⁰x = x and y^{u+1}x = y (y^u x). Require some subtree
(y^u x) y with u ≥ 2 in a tail. Let R be the maximum u−1 over
these subtrees. **One algorithm, given the letter and two finite
nonempty application trees of P, decides unrestricted βη conversion
of their translations.** Neither input needs to normalize.

The claim includes the positive ties left by [C142](../research/claims/C142.md),
and R may be smaller than the maximum D there. In the
[paused restriction draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5d1998d83a21c3ca8eff4bd714b25e87add670a6/notes/2026-12-14-sole-boundary.md)
one would have to know a largest recurrent count and a threshold
for that count. We will use neither. The
[unrestricted one-letter question](../research/questions/Q005.md) is **open**.

The main idea is to stop the long descent of a positive pair while
**both** indices are still large. Stopping works only against the
terms needed in comparing the inputs. First prove that deleting
these rules preserves the input comparison. Then we can work with
arbitrary contexts in the smaller system.

## 1. Ingredients

Use §§2–3 of [Counting back to a shared argument](../paper/length.tex)
at [the main revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/fe1539aa4405fe7c7e1d8f8b31512c0a38d83f8c/output/pdf/length.pdf).
Here is the interface, including why this syntax suffices. Denote the
argument after x by A(x,y). A value is a stack n_i or σᵏr on a
rigid r, with σ n_i = n_{i+1}. Rigid roots are J(r,v) with v any
value, K(i,j) with i>0, Q_j(r), or Z_k(r) with k>0. Other indices
are nonnegative. Put Z₀=Q₀. Evaluate P as n₀ and application by
the first applicable clause

    n₀ · b = σ b                    r · b = J(r,b)
    n_i · n_j = σ K(i,j)  (i>0)     (σ^{k+1}r) · n₀ = Z_k(r)
    (σ r) · n_j = Q_j(r)            (σ a) · b = a · A(a,b).

Products are total by the two inductions of §2. Every nonleaf of A
contains both variables. In particular a product involving a nonstack
is a nonstack and keeps the union of literal K's, ignoring multiplicity.
On a rigid v apply A(n_t,−) for t=i−1 down to 0 to form H_i(v),
with H₀(v)=v.
The rules are

    K(i,j) → H_{i−1}(A(n_{i−1},n_j))
    Q_j(r) → J(r,A(r,n_j))
    Z_k(r) → a · A(a,n₀)             (a=σᵏr, k>0).

All open to J. Both unary left children are the parameter. In a
K rule at j>0 the second spine product is Q_{i−1}(K(j,i−1)).
At j=0 it is σ K(i,i−1), so the third product is rigid. If d=3
the required subtree makes V₃ a nonstack on every pair of stacks.
Indeed at y=n₀ a positive stack is applied to n₀,
and at positive y already y x is a nonstack. Enclosing products
retain it. These facts suffice for the root and product arguments.

Write ≈ for finite congruence. The reduction in §3 applies in both
directions. [C121](../research/claims/C121.md) gives weak joinability
for full βη equality since A has head y with a nonempty argument
list. A weak step preserves the value modulo the rules by opaque
rigid substitution and the product equations. Conversely the word
representatives of §3 respect application and each rule. In particular
a prefix P can be cancelled in the K check by weak joinability,
since no root step can contract P on a single argument. Thus ≈ on
input values is exact. No step assumes a weak normal form.

Equality in any system retaining a subset of the K rules is having
a common finite reduct. The parallel proof of §3 joins parameter
reductions in each copy. It also works when omitting unary rules by
symbol. Project rigid roots to either child of J, opening once if
necessary. Equal active roots have equal corresponding children,
also when a common reduct retains a name. An inert K matches only
that literal. One can also strip a nonstack prefix or project to the
parameter of equal unary symbols.

**Deletion principle.** From the two values form the set reached
by any finite sequence of these projections, stopping at a specified
set of K's, including the starting values. Exposed children and
unary parameters are allowed even without a comparison partner.
Suppose each stopped constant equals only itself among reached terms
in the old system. Deleting its rule and those of all the other
stops preserves equality on the reached set.

For the nontrivial direction induct on the size of a common reduct.
If either root is stopped, use the hypothesis. Stacks and retained
constant roots of the reduct give literal identity. Strip a common
prefix. If the reduct retains a unary symbol, both original roots
have this symbol and the parameters reduce to its parameter. If it
has root J, each original root is J or opens to J. Any reductions of
the parameter before opening can be repeated after opening in each
copy. In both cases the required smaller comparisons are on reached
terms with proper subterms of the same reduct as common reducts.
Restore the root by congruence and the retained equations. The
reverse inclusion is immediate.

## 2. What was the last constant opened?

Let h be the greatest tail height, leaves of height zero. Call a
K(i,j) positive when j>0, and write F_i=K(i,0) and E_j=K(1,j)
for j>0. Its size here means max(i,j). The support of a term is the
set of its literal K's. Define b(t) to be the maximum of zero, all
K coordinates, all stack indices and all Q indices in t. Do not
count positive Z indices or prefix counts.

* Prefix removal on a nonstack and taking a literal child do not
  increase b or add support. Unary opening does neither. To check
  b, a two-nonstack product adds no stack or name. In either mixed
  order with n_j all new stacks and Q indices are at most j. In
  the induction of §2 the left-stack case uses n_{j−1} and nonstacks
  if j>0, or adds just a prefix at zero. In the other order the
  direct calls create at most Q_j or a Z. The recursive case
  evaluates A(a,n_j) with a nonstack, so every nonleaf is a
  nonstack and the only stack leaf is n_j. Use the same smaller
  prefix count or direct calls as in §2. This proves the assertion
  also in a unary opening, where only n_j or n₀ is supplied.
* In a K(i,j) opening set B=max(i−1,j). Then b of the opening is
  at most B+h+1, and **each** literal K has size at least B.
  To see this, compute tail records as on p. 4. A pair of numbers
  (0,q) gives q+1. A pair (p,q) with p>0 records K(p,q) and
  gives a star. A star propagates, with all records kept. Numerical
  outputs are at most B+h. For two positive leaf assignments
  only bottom pairs record, giving K(i−1,j) or K(j,i−1). For
  one positive assignment every positive numerical value is at
  least B, since bottom pairs use distinct variables. The case
  B=0 has trivial lower bound. The spine supplies K(j,i−1)
  for j>0 or K(i,i−1) at zero, allowing the extra 1. The mixed
  bound above covers all further operations, including H_{i−1}.
* Consequently if a nonstack t was reached after one or more
  K openings, every literal K in it has size at least b(t)−h−1.
  Its support is contained in that of **one** opening, the last
  one. Opening a K replaces the entire current term at the root.
  Opening a unary root in the meantime only copies its parameter.
  In particular, if t contains a positive K(p,q) with
  |p−q|>h+1, the last opening must have been on two positive
  leaf assignments. Its entire support is contained in
  {K(p,q), K(q,p)}. For one positive assignment both positive
  coordinates lie in [B,B+h], and the spine has difference at
  most one. For B=0 the height bound suffices.

These statements concern projections. Arbitrary reductions deep
inside a term need not preserve the last assertion.

## 3. Reading a large coordinate

Read the right stack index or * for a nonstack at each exposed J,
then go left. For a rigid t this reaches a first literal constant
by descending its syntax, taking the parameter at a unary name.
The finite part before this literal uses only numerals ≤ b(t).
Use the following facts from pp. 4–5 in the **full** system.

* K(i,j) starts with a run of index i, namely W₀ … W_{i−2}.
  Each W_t has length d, ends in t,t, and the other entries are
  t for a tail x and * otherwise. At a positive K the next
  constant is K(j,i−1) at offset di−1, just after a star.
  At F_i it is K(i,i−1) at offset di−2.
* A run of index q≥h+8 in a constant sequence starts at a genuine
  constant of first index ≥q (alignment). In particular no
  constant of size <H can show a run of index H≥h+8 anywhere.
  The two transitions above never increase size.

We give details of the numerical margins. Compute the input
values, let m be their maximum b and take

    c = h+3,   L = c+2,   a = 4(m+h+L+10),   s = 4a.

Consider r=a or a−L and H≥s. The first part of the left
trajectory of K(r,H) alternates

    K(r−u,H−u), K(H−u,r−u−1)      (0 ≤ u ≤ r−2),

then E_{H−r+1}, F_{H−r+1} and only smaller or equal sizes.
In particular **every** first index ≥H−c occurs at a position
K(H−u,r−u−1) with 0≤u≤c. Indeed r−1>c and r<H−c.

**Extraction.** Suppose a rigid term t has the same observations
as K(r,H) and was reached from an input by the projections in
§1, in the full system. Its first left literal is one of

    K(H−u,r−u−1)  or  K(r−u,H−u),       0 ≤ u ≤ c.

First b(t)≥H−2. If the first literal is at or before the
start of the H run, alignment gives size at least H. Otherwise
look at the following H−1 run, after the intervening small
group. If the first literal is at or before this second start,
alignment gives size at least H−1. If later, the last entry
H−2 of the H run was already read before reaching the literal.
These cases give the bound. Since m<H−2, a K must have opened.
By §2 the first literal K(p,q) has max(p,q)≥H−c.

If p≥H−c, its run must start at a displayed high position
with first index i=H−u≥p. For q=0 the second run of index p
at dp−2 would start strictly inside that positive group,
contrary to alignment. For q>0, i>p is impossible. At the
one-based position dp−1 the shorter positive group ends in
a star and the longer has p−1 from W_{p−1}. Thus i=p.
At the next offset the two positive constants are K(q,p−1)
and K(r−u−1,p−1). The same last-star comparison for the
shorter proves q=r−u−1, even if q=1.

If instead q≥H−c, first go to K(q,p−1) at offset dp−1 from
the literal. The preceding high-index argument gives q=H−u
and p−1=r−u−1, including the exclusion of p=1. This proves
extraction. In the second displayed possibility with u=0 the
literal must be the original root of t. Indeed the first high
run starts uniquely at dr−1, and the literal needs exactly
dr−1 steps to reach it. Every nonliteral rigid root takes
at least one step to its first literal.

## 4. Stop before reaching large E

Allow all F_i for now. Require a positive K(i,j) to satisfy

    max(i,j) ≥ s   implies   min(i,j) ≥ a.

Stop at K(a,H) for every H≥s. No upper bound on H is needed.
The inputs are allowed. All projections before a stop preserve
the restriction. For i>1,j>0 a successor has coordinates i−1,j
in some order and can cross the lower bound only at a stop.
At E_j or F_i the support calculation in §2 puts both positive
coordinates at least B when a size ≥s is reached, with
B≥s−h−1>a. Unary rules introduce no K.

**Claim.** A reached stop equals only itself among terms reached
before or at stops, under full ≈.

If no tail contains x y, no stop is reached. Indeed a positive
pair from an input, E or F has |2(i−j)−1| at most
2(m+h+1)+1 by §2. Subsequent positive-to-positive steps then
only use K(j,i−1), preserving this absolute value. At a stop
the absolute value is at least 2(s−a)+1.

Otherwise suppose K(a,H)≈t for a reached t different from this
stop. Extraction with r=a shows that the first left literal of
t is one of the two displayed pairs. The case u=0 with the
high coordinate first is excluded by the allowed region, since
a−1<a. With the high coordinate second it would give t=K(a,H).
Thus u≥1. The coordinates differ by more than h+1. By §2 all
of t's support has

    maximum H−u < H,        minimum at least a−c−1.

Follow a fixed path from K(a,H) to K(a−L,H). At K(v,H)
select the literal K(v−1,H) contributed by x y, since both
assignments are positive. It survives every enclosing product.
In the opening choose a child containing it, strip prefixes and
take left children at unary names to enter their parameters.
Each move after opening descends through syntax, with no
intermediate constant root. Repeat L times. **This side of the
comparison is using full rules**, including the rule at the
original stop. The path may leave the allowed region.

Every rigid position on this path shows a run of index H
somewhere on its left trajectory. Indeed the head literal of
any rigid part of the opening is K(H,v−1) or K(v−1,H).
The latter leads next to K(H,v−2). The endpoints have the
same property. Here v−1≥a−L>1. Project equality along the
path, starting the other side at t. No K on that side can
be opened. A first such literal would have size <H and could
not show the required run by alignment. Prefixes agree by
sort. Thus the other term remains reached, with support contained
in the original support, at every step. At the end extraction
with r=a−L forces a literal of minimum at most a−L. This
contradicts L=c+2 and proves the claim.

Apply the deletion principle. From now on take the positive
stops to be inert. The remainder of the proof makes no
last-opening assumption on arbitrary contexts.

## 5. The other two finite bounds

**The F column.** Use the new congruence, with positive stops
inert. Choose k≥s+2h+10. For each such k let T_k contain all
values with the positive restriction above and F indices at most
k+R−1. No other restrictions are imposed. For i>1 the only F
literals in the opening of F_i arise from a numerical operator
applied to a zero y. This operator must be y^u x for u≥0, so
the index is i+u−1≤i+R. In particular F_{i+R} occurs. At i=1
the height estimate suffices and the same chosen subtree still
produces σ F_{1+R}. An allowed E_j has j<s and can give F
indices at most j+h+1. A positive pair with i≥2 gives none.
Thus below k all active rules preserve T_k. The entire opening
of F_k lies in T_{k+1}, **even if positive coordinates exceed
k+R**.

Here are the descent details of Appendix D in this setting.
Temporarily omit F rules above an arbitrary ceiling e. Descend
on k to show F_k equals only itself in T_k. Above e this is
immediate. Otherwise choose an occurrence of F_{k+R} in the
opening and follow it as in §4. Apart from the endpoints no
visited root is a constant. All visited terms lie in T_{k+1},
hence in every later set. No preterminal position can equal
an F_l with l>k from T_k, by separation at l. At the endpoint
separation at k+R excludes every match in T_k.

Suppose F_k equals a different term t in T_k. Transport a
match along this finite path, starting with t. Whenever the
match is F_k, replace it by t using transitivity without moving
on the path. A higher F is excluded above and an inert positive
stop cannot match. All remaining projections stay in T_k.
This gives the impossible endpoint match. Every finite proof
uses only finitely many F rules, so the conclusion holds
without the temporary ceiling.

Fix k=s+2h+10 and stop also at F_k,…,F_{k+R−1}. Separation
holds in T_k for every such F, by nesting. We may delete these
rules by §1. Bound the size of positive constants now by

    b = k+R+h+2.

This covers both inputs and all active F and E openings in T_k. Other
active positive rules do not increase size. Thus the retained
alphabet of constants is finite. One may delete all other K
rules outside these bounds, since the reached set cannot
encounter them.

**Reaching an inert constant.** In this finite alphabet every
nonstack reaches a stopped K. Strip prefixes and take left
children to a literal. Unless already stopped, continue left
to F₁ as on p. 7. At a positive pair the coordinate sum drops.
From F_i with i>1 three transitions reach K(i−1,i−2).
Now follow occurrences from F_i to F_{i+R}, stopping at the
first mark. The jump works at i=1 and cannot skip the marked
interval. In particular the finite set may include inert
positive pairs that are never needed.

**Unary indices.** Use the congruence with these K rules
removed throughout §§5–7 and Appendices B–C of the length paper.
Breadth-first search to the inert constants gives an invariant
finite distance on nonstacks over the retained alphabet, by
projection and inertness. In a rigid context on one parameter
without literal constants, all paths to a stop enter a copy
of the parameter. A unary name adds exactly one to distance,
a prefix adds one and J adds one to the minimum over nonstack
children. This gives the positive weights and the equality of
left lengths over the same argument used in §6.

Take j₀ at least zero and every Q index in the inputs and
retained active K definitions. Choose k₀>h+4 above all their
Z indices with d(k₀+1)−1>(d+1)h. Keep Q through j₀ and Z
through n=k₀+R−1. Mark Z_{k₀},…,Z_n. All these choices are
effective. In Lemma 7 the only possible large new unary index
at x=σᵐz,y=n₀ comes from (y^u x) y and is m+u−1≤m+R.
The other bounds are unchanged. In particular a Q rule cannot
increase its Q index and all new positive Z's there have
index at most h.

For m≥k₀ take S_m to allow the retained constants, Z indices
through m+R−1 and arbitrary Q indices and prefixes. Compute
lengths and distances in the system with all unary rules,
before imposing any proof ceiling. The copy in Appendix B is the chosen occurrence
with u=R+1. At positive m it evaluates to Z_{m+R}(z) in the
last layer. The proof uses the tail height, the length
d(m+1)−1 of the right context and this actual exponent. It
uses no maximum on other Y records. It gives a path whose
proper intermediate matches to Z_m on any argument have
exposed left child r after substituting the parameter r for z,
and whose other positive unary roots before the endpoint
are below m. The path consists of nonconstant roots. Inert
K's cannot equal such roots. Descend as in Appendix C with
a separate finite ceiling on Z rules. The path lies in the
next unary set by the bound just proved. Higher matches are
excluded by descent, and a return has the same parameter up
to equality by left projection. Thus among terms in S_{k₀} a marked unary name
matches only the same symbol with equal parameter. No ceiling
is chosen by the algorithm.

**Termination and both answers.** Use §7 with this alphabet.
Compare stacks literally, strip agreeing nonstack prefixes,
test inert constants literally and enforce marked unary
symbols. For equal unary symbols compare parameters. Accept
identical constants. Otherwise split rigid terms by their J
children. Reject sort clashes. Every required child of a true
pair is true with smaller minimum common reduct size in this
last system, by the argument of §1. The finite bases are the
input values and retained constants and active K definitions,
closed under subterms, with literal stacks of the unmarked
unary rules. The frames are prefixes, unary symbols and
J-rooted subcontexts of those unary rules. Replacing a frame
uses only the top frame and branch choice over the unchanged
suffix. On nonstacks require equal distances. With B the
maximum base distance, N the number of ordered frame pairs
and W the maximum one-step increase bound of §7, reject
distances above max(B,initial distance)+NW and repeated
description pairs on the branch. The replay proof of §7
applies because each frame has positive weight and the basic
moves have no whole-list shortcut. There are finitely many
remaining descriptions. The cost and replay bounds preserve
every true pair. Conversely acceptance gives equality by
induction on the finite comparison tree.

This yields the input answer by the two deletions and §1.
The proof requires no bound on the sizes of arbitrary
intermediate lambda terms.
