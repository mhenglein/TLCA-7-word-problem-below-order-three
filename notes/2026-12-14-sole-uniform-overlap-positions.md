# Recovering two inputs before an arbitrary tail

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-overlap-route.md) · ordinary proof, part 1

## 1. Reading the letter

Take P x y=x A where

    A = C W_{m−1} … W₁ W₀,    C = y V₁ … V_k.

Each V or W is any application tree
on x,y. Require k≥3, or k=2 with a
nonleaf operator in V₁. Thus C always
evaluates to a rigid term in [the
ordinary and separate systems](2026-12-14-sole-uniform-layer-values.md).
Use those systems, products, levels,
floors, ceilings and bounds. The
opening of B(a,b) now has a literal
J spine of length m with right slots
W_i(a,b), numbered **from the right**.
Only positions i with W_i literally x
or y will count. Call them observations
and use their leaves as labels. There
will be both labels, so the opening
keeps both inputs literally. All the
sort, commutation, confluence, exactness
and level arguments in that reference
apply. In particular an active root
can open before reducing its arguments.

Let p be the greater of the first
indices of the two labels. Use any
integer q with p<q<m passing the
following test.

1. Both labels occur between p+1
   and q inclusive.
2. For 1≤t≤p and each label z, some
   i with t≤i≤q has W_i=z and W_{i−t}
   a leaf.
3. For every 1≤t≤q the pairs

       (W_i,W_{i−t})     t≤i<m, both leaves

   include at least three distinct
   ordered pairs.

Letters can be tested by finite search
over k and q. In particular the third
test may use observations beyond q.
A [shorter alternative](2026-12-14-sole-uniform-leading.md)
is already available when the right
end consists of leaves containing
both labels.

### A family passing with any number of final slots

Write the following positions starting
at i=0 and proceeding **toward the
left** in A. For r≥1 take

    r arbitrary slots, x, y, r copies of x, y, r+1 copies of x, y.

Take q=2r+2. The arbitrary slots
may give earlier observations. We
have p≤r+1. Both labels occur at
2r+1,2r+2, which proves the first
two tests. For the third subtract r
from the indices of the fixed block.
It has length 2r+5 with y at 1,r+2,
2r+4. At any shift t through 2r+2
there is a y followed t positions
later by x and also an x followed
by y. Use the first and last y
respectively, switching to the middle
one if the chosen pair is yy. If
there is no yy, there is xx. At t=1 use the run of
r+1 copies of x. For t≥2 and
length of overlap at least five,
each interval contains at most two
y. For overlap three compare xyx
with xxy. For overlap four and r≥2
compare xyxx with xxxy. At r=1
and overlap four there is yy.
This proves all the tests independently
of the trailing r trees.

## 2. The left path

At a literal J or an active B use L
and F for the two children of the
exposure. They are defined on the
corresponding equality classes, with
no decrease assumption. For an active
B(a,b) and 0≤t<m write S_t(a,b)
for the literal J segment after t
left choices, opening B at the start.
At i≥t with i<m the observation

    F L^{i−t} S_t(a,b) = W_i(a,b)

is literal. Here the left choices
are taken first.

At an arbitrary ceiling, if B(a,b)
and B(c,d) are equal then their
respective arguments agree. Indeed
use a surviving B or the two labels
on the openings. A second fact covers
an overlap. If

    S_t(a,b) ≈ B(c,d),          1≤t≤q,                 (1)

then **all four arguments agree**.
The right side must open. The slots
at each pair in test 3 equate the
indicated members of (a,b) and (c,d).
Three edges in this bipartite graph
on two vertices on each side connect
all four.

Here is a useful strict size consequence.
For t≤p+1 every literal representative
of S_t(a,b) has both a and b up to
equality among its proper subterms.
Indeed take a desired label at some
i∈[p+1,q]. If a literal B occurs on
the left path at depth j≤i−t,
including at depth zero, apply (1)
at shift t+j, or injectivity when
that sum is zero. Its operands give
the required subterms. Otherwise take
the literal right child at depth i−t.
These positions exist by confluence
since the comparison on S_t is with
a J spine. Thus both arguments have
strictly smaller minimum representative
height. At an inactive B its literal
arguments work on every representative
by common reduction.

We use height with leaves of height
zero and each constructor one above
its largest argument. The count on
a positive ordinary prefix is a label.
Neither L nor F in isolation has to
decrease minimum height.

## 3. A rank lemma

Use [proofs between the two ceilings](2026-12-14-sole-uniform-layer-ceiling.md#1-rank)
with charge **one** at every rule.
Write ≡ for the old ceiling H and
≈ for H+1, keeping any separate
ceiling fixed. Use classes for ≡
as the objects of the proofs. The
equivalence with ≈ and the statements
about newly available exposures
continue to hold. We replace the
projection claims there by the
following facts.

Suppose B(a,b) has a proof of rank
n against a literal T. Each of a,b
has a proof of rank at most

    max(0,n−1)

against a **proper literal subterm**
of T. When T itself is B(c,d) we
may use the corresponding c,d.
In the general case the subterm can
always be chosen as an operand of
a literal B on the left path through
depth 2p, or a literal right child
through depth 2p. A path to a literal
B here takes only literal J steps.
In particular the subterm choices
preserve every level bound.

### Two B terms

At rank zero use injectivity for ≡.
At a B rule the premises work since
the arguments of each presentation
agree modulo ≡ by the same argument.
Otherwise use the J proof on the
actual exposures. It suffices to
follow the first occurrence i≤p
of the required label. At J rules
go left through depth i and take
the right pair there. At depth
j≥1 on this walk the actual two
terms represent the literal J
segments S_j(a,b), S_j(c,d). The
segments are taken from H+1
openings, even if one B was inactive
at H.

If an equal-class proof intervenes,
use the remaining literal positions
to obtain equal classes for the
desired operands. If a B proof
intervenes at j≥1, its two presentations
are each equal to the corresponding
literal J segment modulo ≡. Use (1)
on **each** side at H. The chosen
argument on each side thus agrees
modulo ≡ with the first operand of
the corresponding presentation. Its
premise suffices. Formula (1) here
only needs the literal J segment
and its slots, even when the original
outer B was inactive at H. Every
positive-rank conclusion uses a
smaller proof.

### A literal J opponent

At rank zero use the direct position
i≤p of the desired label, switching
to a literal B operand by (1) if a B
is encountered first. At a B proof
use the same choice against the old
B presentation of T and the appropriate
premise. Hence consider a J proof.

Use again the first position i≤p.
If the literal J chain of T continues
through depth i, take the right child
there. Otherwise let u in [1,i] be
the depth of its first literal B.
No other stop is possible since the
outer layer exposes through i and
the proof implies ≈. By test 2 replace
i by k≤q with the desired label and
with W_{k−u} a leaf. In the first
case put k=i. Following to the new
position now gives the required
argument on the first side and a
literal subterm on the second. Indeed
in the second case the B at u has
to open at H+1 and the slot k−u
returns a literal operand.

It remains to justify the rank if
the proof stops using J before this
pair is reached. At any depth j≥1
through k the first side is the
literal J segment S_j(a,b). If
the classes agree at H, the rest
of the positions are available at
H on both sides. This follows by
comparing with that segment, so
a B still needed on the second
side must already be active. The
chosen results agree modulo ≡.

Suppose instead that a B proof
intervenes there. By (1) the
desired argument on the first
side agrees modulo ≡ with either
operand of its presentation. On
the second side we need just one
operand of its old B presentation
represented by a proper literal
subterm of T through the indicated
depth. We specify the cases.

* If the literal B at u was already
  passed, then j>u. The second term
  is a literal J segment at shift
  j−u≤q on that B's operands.
  Apply (1) at H. If j=u use
  ordinary injectivity.
* Otherwise the current term is
  a literal J subterm. If j≤i
  and there was no B through i, the
  desired right child at i might be
  too early to read either input of
  this new presentation. Instead take
  an observation at relative depth
  at most p, stopping at an earlier
  literal B as in the rank-zero case.
  The same procedure works before
  reaching u.

Pair the obtained operand with the
corresponding operand on the first
side by the B premise. All the
proofs so obtained have the required
rank. The last case can use absolute
depth j+p≤2p. All other cases
use actual subterms through p
only. We refine
the symbolic application of this
argument in [part 2](2026-12-14-sole-uniform-overlap-images.md).
