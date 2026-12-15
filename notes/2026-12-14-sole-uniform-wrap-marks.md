# Two right choices at an intermediate mark

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [paths](2026-12-14-sole-uniform-wrap-paths.md) · ordinary proof, part 2

In addition to part 1 require

    V_t=y ⇒ V_{d−t}≠y     for 1≤t<d.                      (2)

This excludes a middle y at
t=d/2. Write P_t for the partial
spine y V₁ … V_t evaluated at
the inputs of the current layer.
We use full openings and the
usual collapse in unary exclusions.
We check the positions required
on the following left walks,
before the stripped end.

* [Ground lowering §1](2026-12-14-sole-uniform-spaced-ground-lower.md#1-intermediate-positions)
  uses first arguments n_i,
  i from 0 or 1 through N−1,
  with a nonstack end. For E
  allow any such end. For G use
  only the original proper
  intermediate positions with
  stripped end a bounded plain
  image. This includes the start
  of the shorter list and excludes
  the start of the full list.
* [Unary reading §5](2026-12-14-sole-uniform-spaced-unary-read.md#5-walks-needed-for-small-representatives)
  uses first arguments σ^i r,
  i from 0 through N−1, end
  σ^p v as there, p≤a. It also
  uses the single layer in
  U_m(v), m≤a on an arbitrary
  rigid v. Its first argument
  is n₀.

Keep the same margins, so
every mark index j exceeds N
and all fixed low thresholds.

## 1. Necessary observations

The marks E_j and U_j(s) are
layers on n₀ and a high second
input b, respectively n_j
and σ^j s. Thus F² gives b.
At any position P_t with
1≤t<d of the marked layer,
F can give that same high
index or count only if V_t=y.
Indeed the first product at
a positive stack has a prefix,
and the second has an inserted
nonempty delay. At a high prefix
the first product has such a
delay. When F enters a nonempty
delay its result is rigid.
All other attachments give a
slot directly. With x=n₀ a
nonleaf slot can attain the high
stack sort or high prefix count
only by successive zero additions
on y and then strictly exceeds j.
A comb ending in x is low. Here
only results of positive count or
stack sort are at issue.
For t=1 on a positive stack
the actual left walk has
stripped the first product.
It gives H_j on the first
slot value. At this large
j the outermost layer has
rigid F child by (1), so
cannot give n_j.

## 2. Positions on the competing walks

Every current layer has a
nonstack second input w. At
P_d use (1) of part 1. A
stack cannot be seen and the
count of w in either unary
walk is through a.

At t<d the first F from P_t
either gives V_t directly or
enters a nonempty delay when
t=1 with prefixed w. In the
latter case another F gives
a rigid J by (1). With a
nonleaf V_t the first F would
have to give a rigid value.
Its product must therefore have
a nonstack operator. At positive
operator count the next F again
enters a nonempty delay. Otherwise
it gives the immediate operand.
This operand cannot be the high
value. In the ground walk a
stack in a subtree is n_i or
a low stack from zero additions.
In the unary list all counts are
through max(N−1,p) by the
two-nonstack calculation. At
ordinary U_m counts are through
m+h+1. This reasoning includes
a designated square.

If V_t=y, w must be rigid since
F of the mark is rigid. By t
left steps on P_t the mark
must give w as well. Taking F
there must give b. This requires
V_{d−t}=y by §1, contradicting
(2). This covers also t=d−1
by the first-product cases.

At V_t=x a stack or a positive
count is excluded by the same
rigidity. There remains the
zero level of the unary list,
where F gives r itself. Then

    F r ≡ σ^j s.

Taking d left choices from the
matched position gives s, since
this is the actual parameter
walk at U_j. On the other side
those choices reach the same
position within block one.
Continue left to the selected
slot of block k=20g, or the
corresponding index at the
larger scale. Use part 1 §3
to observe σ^k r from s.
The two observations give
opposite strict decreases of
minimum size by [the jump
bound](2026-12-14-sole-uniform-final-y-prefix.md#3-the-cost-of-testing-a-parameter).
This excludes the last case.

The G exclusion on those proper
positions is unchanged by part
1 §2. The bounded plain end
is used for displacements near
that end. The full list itself
can give G_j on the image of
I_{j−N}(n₀). The Z exclusion
uses the right child of an
attachment as an ordinary slot
or a delay at the first product.
Its left path lengths and the
later test are exactly those in
[hidden-slot retention §2](2026-12-14-sole-uniform-final-y-retention.md#2-reading-presentations)
with H*. No new position on
the right path is needed for
this exclusion. Thus both sorts
of intermediate mark are excluded
in each pass.

## 3. A counterexample without (2)

Take d=5,

    V₁=V₄=y,     B=y V₁ V₂ V₃,     V₅=B y,

with finite earlier cost, for
example the two halves of
[the four-block example](2026-12-14-sole-uniform-exits.md#consequences)
at V₂,V₃. The cost assumption
on B holds since the earlier
slots acquire only additional
left edges. For either mark
(use s=r in the unary case)
put v=(B y)*(n₀,b). The mark opens
literally to

    J(v,v).

Take the rigid end v in the
lists above. The first product
of their last layer is also
literally J(v,v) because V₁=y.
This works at U₀(v) as well.
The end has a symbolic expression
by using the special index j−N
in place of b, a plain expression
in the ground pass and a nonpure
one of low ordinary level in the
unary pass. In the ground pass
with positive special input
the first product is a prefixed
raw, the second an ordinary
application on its stripped term
or Q with ordinary low or
special right index.
The last y is attached literally.
At a special prefix the first
product is a designated square
and the following arguments are
attached literally. Thus v
is allowed by both tests.

This refutes the proposed
intermediate exclusion without
(2) even at unbounded indices.
It gives no negative conclusion
about decidability or about a
different method of moving a
representative.
