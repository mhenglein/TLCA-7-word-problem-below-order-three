# Transporting the closest addresses

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-address-paths.md) · ordinary proof, part 2

Use the notation of part 1. Call
a term old if it has no occurrence
of D. Projection from an old term
at a root other than P,Q stays old.
Write r=h+1. Throughout take

    min(m,f) > 4B(2r+3).

## 1. A bound on changes of parameter

Starting on **any old term**, at
every P or Q encountered along a
path with at most r right choices,
the parameter is old. This includes
visits after a previous use of P
or Q. For ground rules there is
nothing to prove. In the unary pass
this assertion needs an argument
because a newly exposed term can
already contain D.

Count a unary label by p for U_{i,p},
C_{p,j} and S_p. Say a term satisfies
G(t) when every occurrence of a
unary label of count above t in it
has old argument. A label can itself
be D. Old terms satisfy G(0), and
the property passes to all subterms.

The following facts apply to the
templates on a fresh formal argument.

* In an unedited unary template of
  count p every new unary count is
  at most max(B,p+h), and every new
  unary of count above B is on
  the bare formal argument.
* In a ground template every unary
  count is at most B before root
  editing.

For the first assertion use [the
product formulas](2026-12-14-sole-uniform-brief-products.md#1-products).
On two nonstacks the only new unary
names are S. More precisely, every
new S of positive count k comes on
one of the two stripped inputs that
had count at least k. This follows
by the induction on the sum there.
Within any layer a nonleaf is rigid,
so a positive argument of a designated
square is an input to that layer.
A recursive product uses a smaller
sum, with any positive count again
on an input to the layer. In D the
first input count decreases and the
second is zero after one layer.
This also covers S templates.

In U the initial second input and
in C the initial first input is
the formal argument at count p or
p−1. In the first layer a large
nonstack count can only be obtained
on that argument by a chain of
at most h zero operators. Indeed
a positive stack application has
count through h+4, a nonstack
operator gives count zero, and
other counts raised by zeros are
therefore through 2h+4. This proves
the assertion for mixed calls too.
The output of a U layer is rigid.
The first C layer gives a nonstack
of low count, since a high result
would require an entire right comb
of zeros ending in the high leaf.
Such a tree cannot have mixed
bottoms. Later U layers start with
zero count, and later C layers
use two nonstacks with the only
possible high input still on the
formal argument. Ground templates
have only the small counts throughout,
as in [the unary table](2026-12-14-sole-uniform-exits-unary.md).

Inlining C or S on a U left path
increases the bound to max(2B,p+2h).
Any newly inserted label of count
above 2B must have come from a
call of count above B and is again
on the original formal argument.
The same estimates give 4B for
ground right sides even after
exposing an edited unary root.
The low ground alias has no effect
on these bounds.

It follows that for t≥4B one
exposure or choice from a term
satisfying G(t) gives G(t+4B).
Indeed a new label above t+4B
requires an expanding unary root
above t and is on its old parameter.
An arbitrary run of L choices also
gives G(t+4B), with just **one**
increase. At a J descend to an
original subterm. At a ground rule
the whole opening satisfies G(t).
At a unary follow its literal left
path. If the run ends partway,
the single-exposure bound suffices.
Otherwise at the parameter we have
G(t) again. This proves the assertion
by induction on the length of the
run. Prefix stripping costs nothing.

There are at most r+1 such runs
and r individual R choices. Starting
at t=4B gives a bound 4B(2r+2),
which proves the claim at P,Q.
This proof needs no bound on the
number of left choices.


## 2. Last visits

Let d_P,d_Q be the two minimum
direct costs and δ their minimum.
In a path from an old term to D
using at most r right choices, there
is a last visit to P or Q since
other roots preserve old syntax.
The suffix from that visit is a
direct word on the corresponding
formal start. Indeed §1 gives an
old parameter. If the path enters
it, reaching D will require a
later P or Q. Until it does, all
projections commute with replacing
the parameter by the formal one.
Thus the suffix costs at least δ.
In particular the whole path costs
at least δ. The same statement
holds for the part starting at
**any** visit to P,Q on that path.

These statements concern the path
starting at one old term. There
is no claim that the entire term
remains old after its first visit.

## 3. A necessary factorization

Suppose that an old term rooted at
P equals another old term with a
different root, in the current
equations. Every word in L_P can
be followed on the first term by
substitution, and on the other
by equality, ending at a D root.

* If d_P<d_Q this is impossible.
  Indeed by §2 the last visit in
  the other term must already be
  the first position and have
  root P.
* At equality of costs the same
  reasoning forces the other root
  to be Q and gives L_P ⊆ L_Q.
  Exchanging sides gives equality
  of the sets.
* If d_P>d_Q the other term cannot
  have root Q by the first case
  with roles interchanged. Then

      L_P = T L_Q                                      (1)

  for a nonempty finite set T of
  nonempty words. The right side
  denotes all concatenations.

To see (1), choose w in L_P.
On the other side its last visit
is Q, since a proper suffix is
cheaper than the whole word. Write
w=v u at that position. By §2
the cost of u is at least d_Q.
Follow any z in L_Q at this same
position, reaching D. The cost
of v z is at most d_P, so in
particular the number of R is at
most r. Transport v z back to the
original P side by equality.

On that side the part along v
after its start, including its
endpoint, has no P or Q, since
w was direct. A hit strictly later
would leave a proper suffix of z
to get to D, of cost below δ=d_Q,
contrary to §2. Hence v z is also
direct from the formal P start,
by §2 applied to its initial visit.
It costs at least d_P. This forces
equality of costs, so u belongs
to L_Q and every v z to L_P.
Taking all v obtained this way
proves (1).

## 4. Joint deletion

Apply the same reasoning also
with P,Q interchanged. At equal
cost require L_P≠L_Q. At unequal
cost require that (1) fails for
the more expensive set on the left.
If this test passes then **every**
comparison of old terms involving
one of the roots P,Q requires
the identical root on the other
side.

Delete the two rules together
for comparisons of old terms.
Use the [common reduct induction](2026-12-14-sole-uniform-jumps-cut.md#1-a-private-symbol-at-one-ceiling).
At two identical removed roots use
identity for constants or a smaller
common reduct of the parameters,
using the literal left path if
opened. At other
roots, if the common reduct still
has a name, both sides have that
same name and identity or the
smaller argument comparison applies,
even if the name is active. If the
common reduct has J root, exposing
that root on the original sides
preserves old terms, since those
steps introduce no D.
The children are old and have
smaller common reducts. Matching
prefixes or stacks use
the same induction directly. The
reverse implication follows by
inclusion of rules.

Testing (1) is finite. For each
word on the left try the nonempty
prefixes left by removing a suffix
in L_Q. Keep a prefix only if all
its concatenations with members
of L_Q belong to L_P. Test that
these products cover L_P. This
is exact by (1). All tests stabilize
effectively with H by part 1 §4.
The same holds with roles reversed.

If the test passes eventually,
choose H₀ at least N+2W from
[the low bounds](2026-12-14-sole-uniform-exits-cut.md#2-low-names),
large enough for the bound in §1
at H₀ and every eventual test.
For H>H₀ the inputs are old. The
joint deletion replaces H by H−1
since m,f both decrease by one.
Every finite proof fits some H.
Therefore the two ceilings at H₀
suffice. At these ceilings the
[finite support argument](2026-12-14-sole-uniform-exits-cut.md#5-finite-support)
applies unchanged.
