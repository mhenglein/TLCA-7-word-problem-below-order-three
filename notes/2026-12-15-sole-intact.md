# Complementary slots are allowed

15 December 2026 · [#432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [#236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-15-sole-intact-route.md)

**Theorem (ordinary proof).** A single algorithm takes the letter

    P x y = x A,      A = y V₁ … V_{d−1} (B y),      d ≥ 4

and two finite nonempty application trees on P. It decides untyped βη
conversion, including when both trees diverge, under these hypotheses.

1. B has at least three applications on its left spine.
2. In the earlier slots V₁,…,V_{d−1} there is an x which is
   a whole slot or a right child. Let ρ be the least number of
   left edges within a slot to such an x. Every right child x
   in B takes at least ρ left edges from B.

This drops the entire third condition of the [previous theorem](2026-12-14-sole-uniform-wrap.md).
In particular V_t and V_{d−t} can both be y, even at t=d/2.
The [five-slot square](2026-12-14-sole-uniform-wrap-marks.md#3-a-counterexample-without-2)
with V₁=V₄=y, arbitrary V₂,V₃ satisfying the occurrence test
and B=y V₁ V₂ V₃ gives a strict enlargement of that syntax.
In one [explicit square](2026-12-15-sole-intact-square.md)
the hidden argument has no small representative even after
the shift. We make no claim that every other
sufficient test fails on that square.

## Algorithm and scope of the change

Use the [two-right algorithm](2026-12-14-sole-uniform-wrap.md#algorithm)
with the following effective increases. Write h for **three times**
the actual height of A throughout. The case V₁=x still goes directly
to the [initial-x algorithm](2026-12-14-sole-uniform-two.md).
In the remaining cases use these bounds.

* In the ground pass take width w=h+2 and δ=w+2h+30, with
  i=N+δ. For each fixed ordinary bound C needed by the original
  argument include also the [plain raw separation test](2026-12-14-sole-uniform-final-y-ground.md#3-alignment-and-retention)
  at C+(h+3)(h+1) and floor N−1. Increase the initial N to
  satisfy these finite tests and those of the old proof at N
  and N−1. Only separation is used at the enlarged bound.
  With i₀ large enough also to cover the inputs, take
  H₀=i₀+2w+1 and the measured bound H₀+h+1 as before.
* Recompute the [two unary scales and cutoff](2026-12-14-sole-uniform-final-y-retention.md)
  with those ground data and h. In the fixed-ceiling uses the
  local floor n may range from N−8g to N. Require the same
  necessary tests also at n−1. For example take the initial
  N at least 200M(G)+8g+10. The unary width, δ, interval
  length and support algorithm are unchanged.

Here and below the extra separation tests only set lower
bounds on the initial indices. They ask for no equality oracle.
Use the [exact products](2026-12-14-sole-uniform-spaced-products.md),
[C121](../research/claims/C121.md) and [finite comparison](2026-12-14-sole-uniform-spines.md)
as before. The left and right readings are those of
[the two-right path proof](2026-12-14-sole-uniform-wrap-paths.md).
In particular a layer on a,b has form J(C,J(B*(a,b),b)).
Every use of the complementary-slot hypothesis in the
[two cutoff proofs](2026-12-14-sole-uniform-wrap-retention.md)
is in keeping the opposing walk small. We replace just those uses.

## 1. What has to be transported

Use ≡ at ceiling H and ≈ at H+1. A small representative is a
representative modulo ≡ in T_i. Ground smallness bounds the stack,
K and Q indices. Unary smallness bounds the ordinary U,Z indices
only. In each pass the last w indices through i are marked for
the two respective types E,G or U,Z. An unmarked small root
can expose with small children at H whenever required on the
walk. This includes literal J roots regardless of other presentations.

In [ground lowering §3](2026-12-14-sole-uniform-spaced-ground-lower.md#3-small-representatives)
and [unary lowering](2026-12-14-sole-uniform-spaced-unary-lower.md)
one follows a list of layers down the left side against a small
presentation. The same walks occur in the rank arguments of
[ground §3](2026-12-14-sole-uniform-spaced-ground.md#3-one-image)
and [unary §3](2026-12-14-sole-uniform-spaced-unary.md#3-moving-a-representative).
We need a representative in T_{i−1} for the **shifted** stripped
end of the list. A literal small J is not required at that end.
Rebuilding the shorter list gives the old literal J conclusion
and, for ground raw terms, the first d left positions. The stack
end, positive-count stripping, surviving name and inactive cases
remain as in those proofs.

Use n for the current floor (N on ground). The list on a
nonstack has first inputs n_k on ground, σ^k r in the unary
pass, ending with k=n−1. On ground the first k may be 1 in
the shorter Y walk or after a surviving U₀. In the unary
pass r is the original rigid parameter, possibly in the ambient
extra system. At the new floor n−1 the unary parameter becomes
the fresh ordinary z. The end, apart from an ordinary prefix,
is an image of a plain ground expression or a nonpure unary
expression at the bounds of the cited lemmas. The latter
uses O_{6G} in fixed-ceiling lowering and O_a, a=6g, in
ranked lowering. The ground extended syntax still has **plain**
ends here.

Use the old marked-opponent clause first at the ground raw
root. A full list can have a G presentation at its very start.
Follow the old left walk using the specified representatives.
Stop at the first opposing marked root before the end, if one
occurs. Up to there, use actual common subreducts at H in
fixed-ceiling lowering and the smaller left comparisons in
ranked lowering. In the latter the opposing root is marked
in its H presentation and the two sides agree at H+1.
An identity at any position gives identities on the further
projections available at H. No walk needs to choose a marked
presentation when a specified unmarked one is available.

## 2. The position of a hit

Let P_t(a,v) be the partial spine through slot t of a layer on
a,v. At a prefixed first product use its stripped position
on the left walk. Let ∼ mean the comparison at issue, ≡ or ≈.
For necessary inequalities use full openings and, when needed,
[collapse](2026-12-14-sole-uniform-spaced-unary-return.md).
Identifications by projection below use the actual comparison
ceiling.

The [old mark calculation](2026-12-14-sole-uniform-wrap-marks.md#2-positions-on-the-competing-walks)
still excludes G on the required proper ground positions and Z
on the unary walks. For E_j or U_j(s) write M for the opposing
mark and b for n_j or σ^j s respectively. The calculation up
to its use of condition (2) gives

    P_t(a,v) ∼ M,     1 ≤ t < d,     V_t = V_{d−t} = y,
    v rigid,          F P_t(a,v) = v,     F v ∼ b,
    L^t M ∼ v.

Indeed F² M gives b. Any nonleaf at the competing slot either
inserts a rigid delay or has insufficient stack index or count
in its operand. A literal x cannot give the required rigid
right child, except possibly at unary level zero,
excluded by the two opposed jumps there. A prefixed v cannot
give the hit either. Thus the slot supplies v directly.
Taking t left choices and one right at the mark forces the
complementary literal y. These choices exist at the actual
ceiling since j≤i≤H and the marked layer has the stated
projections. A stripped first product on the ground mark
cannot give b by F, nor can the second product there.

The hit is in the **last layer**. Otherwise v is itself a
layer and F v is rigid, whereas b is a stack or a positive
prefix. In particular the ordinary prefix on the list end is
zero. Put l=d−t. We have t≤l. Indeed if t>l, take l left
steps from the hit. In M the resulting position t has F equal
to b because t≥3 and V_t=y. On the list side position t−l
has F equal to an ordinary slot on a rigid v. Such a slot
cannot supply b. Its only possible stack is the positive
first input and its only possible positive count in the unary
list is n−1. Both are below j.

If t<l use [the complementary child](2026-12-15-sole-intact-child.md).
At t=l use [the first x test](2026-12-15-sole-intact-middle.md)
and move the mark intact. Neither argument recurses at a lower
floor on the one-image assertion.

## 3. An ordinary U at low level

The extra walk at an ordinary U_m in the unary proof uses first
input n₀. At m>0 it still works unchanged. The necessary rigid
second input for a hit is absent. Z is still excluded. Use the
strengthening through d left choices only for these positive m.

At U₀(v) the opening A*(n₀,v) on a rigid parameter specializes
literally and preserves O_a and O_{6G}. All levels introduced
on the opaque parameter are through g by the
[ordinary opening bound](2026-12-14-sole-uniform-spaced-unary-system.md#2-two-kinds-of-bounds).
Do **not** follow the d-step walk to obtain a small v.
At a fixed ceiling, with an unmarked opponent and a common J
reduct, induct on the two proper child reducts of the opening.
At a surviving U₀ take its parameter subreduct and restore U₀.
At a marked opponent keep the original mark clause. Rebuilding
the J when required gives exactly the fixed-ceiling assertion.
This works even if a child contains U₀ again.

In the ranked one-image argument treat U₀ like J or W at a
J proof, with two smaller child proofs. In the
[common-context case](2026-12-14-sole-uniform-spaced-unary.md#a-common-context-f)
allow U₀ also as a starting expression and continue through
its symbolic opening instead of stopping. Stop for an ordinary
U only at positive index. The walk still has at most q≤d steps,
and the symbolic positions through the stop stay in O_a by
the same bound. Thus the only call to the strengthened result
is at a positive U. If the small side meets a mark earlier,
the existing marked-position clause still uses just a
symbolic expression in O_a. The separate raw and no-raw
context cases and the two-image statement need no change.

## 4. Conclusion

These replacements give the same two monotonicity statements
for the sets of successful type and offset pairs and the same
rank inductions at equal adjacent sets. There are 2w possible
pairs in the respective pass. The old finite descent from a
ceiling containing a hypothetical proof therefore gives both
computed cutoffs. Conversely every retained proof is a proof
in the original system. No time of convergence or normal form
of either word enters the algorithm.

The [general question](../research/questions/Q005.md) remains
open. The argument still needs literal end recovery and the
cost bound for entering B. A next test is a right child x in B
strictly cheaper than all earlier eligible x's. At its new
minimum the readout can already be inside the last argument.
