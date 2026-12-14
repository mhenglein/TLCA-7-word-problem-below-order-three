# A list cannot hide among the first observations

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-overlap-positions.md) · ordinary proof, part 2

Keep all the tests and notation of
part 1. Use ≈ for equality at a fixed
ceiling except in comparisons between
ceilings, where we use ≡ at H and
≈ at H+1 as before. Let h be the height
of A. Use [the original bounds and
specializations](2026-12-14-sole-uniform-layer-reflect.md)
with b≥h, M=b+h, K=M+2 and N≥K+4.
The upper-case K here is a test index.
The parameter r of a U specialization
is any rigid term in the target system,
which can itself have special symbols.
As there, put

    D_l(v) = D(–,l,N,Φv)      in G,
    D_l(v) = D(r,l,N,Φv)      in U.

Recall ΦR(v)=D₀(v) in G and
ΦR(v)=J(r,D₀(v)) in U. Call this
term the list image.

## 1. Where a large prefix could come from

In the literal evaluation of any
argument W_i(a,c), a subterm σ^j u
with j>h and u rigid must have its
stripped term u as a literal subterm
of a or c. Indeed an ordinary prefix
count on a rigid subterm which does
not come from either argument is at
most the height of the expression
evaluated so far. At a product,
a new J has no prefixes, a zero adds
one, and a positive stack gives a
single prefix. List entries with
ordinary prefixes use a stripped
operator and a smaller count. Special
operators introduce at most one
ordinary prefix and the special list
I_i adds none. This proves the bound
by induction, allowing both ambient
separate systems.

A representative of D_l(v) has
literal subterms agreeing with the
inputs

    n_j       in G,       σ^j r       in U

for every l≤j<N. Repeatedly use the
two arguments given by part 1 §2,
descending through the second to
the next layer. At an inactive layer
use the surviving literal B. The
corresponding subterm for the first
argument has the indicated sort
and level literally. This also
recovers a literal subterm agreeing
with Φv at the end. In U even D₀
itself has strictly greater minimum
height than r.

## 2. Excluding an early R

Let B(a,c) be active. Compare its
J segment S_t(a,c) with a list image,
where 0≤t≤p. We claim this is
impossible in U, and impossible
at t>0 in G.

In G with t>0 the image is B(0,D₁(v)).
Apply (1) of part 1. Its two arguments
would agree even though the second
is rigid.

In U equality implies by both children

    r ≈ S_{t+1}(a,c),         D₀(v) ≈ W_t(a,c).

Since t+1≤p+1, both a and c have
strictly smaller minimum height
than r. But by §1 the literal value
of W_t(a,c) has a subterm σ^K u
with u≈r. The first statement of §1
places u among the subterms of a or
c. For the height contradiction take
**minimum height representatives** of
a,c before doing the evaluation. This
is allowed by congruence of products,
which also preserves the sort tests.
The contradiction proves the claim.
This argument uses no prior recognition
of lists, no restriction on the sizes
of a,c and no prior exclusion of a
return to r.

In particular a U list image never
has a B presentation, as an inactive
B cannot agree with its J either.

## 3. Symbolic operands

Consider the image of an ordinary
symbolic B or J with a B presentation
at the comparison ceiling. By part 1
its two operands have representatives
which are images of symbolic proper
subterms. For a literal B this is
immediate. On a J take the positions
of the first observations, at depths
at most p, switching to literal B
operands at any earlier B by (1).
No R can be encountered on this
path by §2. We do not take another
step into the right child, which
may itself be a list image.

We will also need the following
stronger version. In a rank-n proof
of B(a,c) against such a symbolic
image, each comparison with a
proper subterm in part 1 §3 can
use a **symbolic** proper subterm
under Φ. The first search of depth
at most p uses the presentation
at H+1, so this follows exactly as
above. After a literal B is found
the proof uses only its literal
operands on that side. When a B
proof at depth j≤p interrupts
before reaching any literal B, the
current J is a symbolic subterm
under Φ. It has an actual B
presentation at H. Start a fresh
search from that presentation at
H. This excludes every R on the
additional path of length at most
p, even if the absolute depth goes
past p. Thus the subterm assertion
does not require excluding R at
all depths through 2p from the
original presentation.

## 4. Disjointness and nonreturn

Use D_b in [the sense of the layer
bound](2026-12-14-sole-uniform-layer-values.md#4-three-simple-bounds),
bounding only pure subterms. A list
D₀ cannot have a representative
in T_M by §1 at K. In U a list image
has only J representatives by §2,
so is also excluded by its right
child.

As in [fixed reflection](2026-12-14-sole-uniform-layer-reflect.md#2-disjointness-and-return),
no image of a nonpure expression in
D_b has a representative in T_M.
Induct on symbolic size. At a special
value the root level suffices. Use
stripping at prefixes, §1 and part 1
at literal B, and the preceding test
at a list image. At J against J the
children suffice. At J against B
use §3. The two operand classes have
representatives in T_M, so the two
symbolic subterms are pure by induction.
They give representatives in T_b.
The B can therefore open with children
in T_M. Now compare the literal J
children. Inert roots do not give
new cases.

In U no nonpure rigid expression in
D_b has image equal to r. Otherwise
trace strict decreases of minimum
height from that image back to r.
A special value strips to r. At a
list image take the left child to r,
which strictly decreases by §2.
At an ordinary positive prefix strip.
At B take a nonpure operand. At a J
without a B presentation take a
nonpure child, a strict decrease
on every representative. At a J
with a B presentation use §3.
At least one operand has a nonpure
symbolic representative there, since
two pure representatives would give
a B through b contrary to disjointness.
Both choices decrease height by part 1.
This gives the contradiction by
descent on symbolic size.

## 5. Recognition and reflection

Compare D₀(v) with an image from D_b.
Test the first input after j choices
of the second, up to j=K. At every
ordinary symbolic B or J on the
opposing path use §3. A U list
image there is impossible by §2.
In G a list image has first input
zero so requires j=0. Any remaining
path gives a symbolic first input
at K. A special value has level
at least N, and a pure input has
level at most b. In U an ordinary
prefix of count K on a nonpure
term cannot work by nonreturn.
Thus in G the only possible match
is another list image, and in U
there is no match for D₀ itself.
In U the **list image** can match
only another list image. Indeed
a B is impossible and an ordinary
symbolic J would have a symbolic
right child equal to D₀. The tests
against h_c use the same root count
and nonreturn as in fixed reflection.

Consequently for s,t in D_b,

    Φs ≡ Φt    implies    s ≡ t

at separate ceiling H−N with ordinary
ceiling H≥N. Use [the induction
on a common reduct](2026-12-14-sole-uniform-layer-reflect.md#4-reflection-at-the-fixed-ceiling).
At two lists the recovered end pair
really has a **smaller common reduct**.
At each layer of the list take the
second child of a surviving B, or
the slot with label y in the common
J reduct. In the latter case the
literal J spine through that slot
persists from both openings. Hence
that subterm is a common reduct of
the two second inputs, even if the
layers opened after reductions in
the inputs. Repeat for all N layers,
first taking the literal right child
at U list images. This justification
uses actual reducts, without assuming
that the choices of §3 commute with
reduction. At other nonpure roots
the same induction uses literal
children of the openings, still in
D_b, and unchanged activation tests.
The specialization direction still
holds at any parameter and admissible
floor.

We next [transfer the rank and
the cutoff](2026-12-14-sole-uniform-overlap-cut.md).
