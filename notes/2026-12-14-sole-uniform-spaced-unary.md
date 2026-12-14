# The second finite bound

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 9](2026-12-14-sole-uniform-spaced-unary-lower.md) · ordinary proof, part 10

Use part 9 with floor N. Take
Φ=Φ_r into either ambient system
on a rigid parameter r. Use Φ′
at N−1 on z into the ordinary
system. Use g for the rank
arguments and G for the enlarged
fixed-ceiling tests of part 9.

In the ordinary system let S(i,H)
contain each type and offset of a
mark on z having a literal small J
representative modulo ≡. Part 9
applied to W_c and R_c(n₀), with
c=j−N at a mark of index j, gives

    S(i,H) ⊆ S(i−1,H).

Assume the opposite inclusion
also. In **both** systems of part 5,
at all extra ceilings, prove
the following implications on
comparisons of rank at most n
as in part 8. Here small means
in T_i and representatives are
always modulo ≡.

1. At two images Φx,Φy of terms
   in O_{a+g} we have Φ′x ≡ Φ′y.
2. At one image Φx of a term in
   O_a against a small representative,
   with r small, Φ′x has a T_{i−1}
   representative. Require a literal
   J whenever the small opponent
   was a literal J.
3. Two classes with small representatives
   are the same.

Use this order at each rank.
At identical classes use part 8
(1) and part 9, or reflexivity.
Thus consider distinct classes.

## 1. Two images

Part 8 gives a proof of rank at
most n on x,y in the extra system
at H+1−N. There they are small
without an ordinary mark. If
their classes already agree,
specialize on z at N−1. Otherwise
at a J proof the exposures are
already active at H with small
children. Use statement 3 at
smaller rank and rebuild. At
prefixes or the extra raw-child
rule the same argument applies.
At a context proof the roots
also expose at H. An ordinary
name free there could not have
a small representative. Use the
smaller proofs of the left pair
and statement 3, then recover
the roots by part 8 §2. Thus
x,y agree at H. Specialization
on z gives statement 1 because

    N−1+(H+1−N) = H.

This step uses statement 3
at a smaller rank in a possibly
different system.

## 2. Meeting a mark

If Φx for x in O_{a+g} meets
a mark on s with r,s small,
part 7 §4 recovers r,s by
the same positive number of
left choices. The argument
there applies at H+1. Thus
the comparison of r,s has
strictly smaller rank and
statement 3 implies r ≡ s.
At identical classes the same
conclusion follows directly by
projection. Replace s by r in
the marked representative,
within its old class. Use
statement 1 at the current
rank against the symbolic mark.
Thus Φ′x agrees with the
preceding mark on z. This
proves statement 2 at a
marked opponent.

## 3. Moving a representative

Use the specified small J when
required. The small side is now
unmarked. It supplies small J
children at H whenever the proof
needs an exposure. In particular
a newly active free name is
impossible on that side.

For pure x and h_c take their
new images directly. For ordinary
prefixes apply statement 2 at
smaller rank to the stripped
pair. At ordinary S,Q,Z take
the left comparison. At ordinary
U use the d left choices of
part 7 §5. Once again the small
opponent stays small and statement
2 at smaller rank applies at
the parameter. Restore the names
and take their small exposures
as needed. At U this also gives
T_{i−1} representatives for **all**
positions through d on the shifted
walk, using its opening on the
new representative. This last
assertion holds also on identical
classes in this unmarked-opponent
case. Follow the same walk at H
and use part 9 at the parameter.

For a remaining J proof on J or W
take both smaller child proofs
and use statement 2 to assemble
the shifted J. The symbolic
children are in O_a. At T use its
square on z including the opening
when required. At R use part 9
for the direct small constructions
at c=0. In the other cases the
smaller right comparison is on
N layers ending at σ^p Φv with
p≤a and v nonpure rigid in O_a.
The dN left choices remain
against small terms by part 7
§5. Use statement 2 of smaller
rank at the stripped end and
rebuild the shorter delay, as
in part 9. A zero operand at R
needing activation has gone
down one level and is active
at H. This completes all J
proofs.

### A common context f

Both parameter paths exist at
H. Indeed a free name at that
ceiling cannot have a small
representative or an old active
presentation. At a proper U
residual its remaining Q or S
step is always active. Follow
the symbolic path of q choices
from x as in part 7 §3.

Suppose a raw position occurs
before its endpoint. It is the
last position and the parameter
on the first side is r modulo ≡.
The index m satisfies m≥N−8g.
Put n₀′=N−8g. Read x at this
floor by adding 8g to every
special offset. Represent f on
the high parameter there by
the special expression e of
offset m−n₀′. Use T for S, R on
the zero stack for Z, W for U
and the corresponding position
in the W body for a residual.
The uncompiled first product
ensures literal specialization.
The old identity on the first
side, transferred by part 8 (1)
at G and lower floor n₀′, thus
gives Φ′x equal at H to the
specialization of e on z at
n₀′−1. On the second side the
same e at n₀′ on its parameter
has the given small representative.
Part 9 applies without a bound
on that parameter and gives
the required result including
the literal J clause.

If no such raw occurs, the
symbolic endpoint x_q belongs
to O_{a+g} and m<k+4 by part 7.
By part 8 (1) at G on the old
presentation of the first side,

    Φ′x ≡ f(Φ′x_q).

Indeed f on x_q uses ordinary
levels through k+4+g<6G.
The actual walk from x to x_q
specializes at both floors,
since an active W stays active.

Stop at the first positive
position l≤q where the endpoint
is reached, the small side
meets a mark, or the symbolic
side reaches an ordinary U.
Until then the small side stays
small. The symbolic positions
stay in O_a through that stop.
The start here can only be
J or W, since T and R would be
raw and ordinary unary starts
were handled directly. At W
use the low ordinary levels of
its body. Later J and ordinary
unary steps other than U simply
take literal subterms.

At l=q use statement 2 of
smaller rank on the endpoint
and restore the low f. At an
ordinary U against an unmarked
opponent use the strengthened
result of §3 above at that
smaller rank. The remaining
choices through q lie within
its d-step path. Again restore
f. Each such restoration can
also give a literal J by opening
the low context.

At a marked opponent before
the endpoint use §2 at smaller
rank. This mark can only be
U_j, since a Z mark against
the symbolic expression at l
would force a raw by part 7 §1.
Let s be the mark parameter.
Take the symbolic term u for
the remaining q−l steps in the
W_{j−N} body. This reaches at
most the raw first product.
By projection of the shifted
equality from §2 we have
Φ′x_q ≡ Φ′u. On the original
small side f(Φ_s u) has the
given small representative.
Apply part 9 to f(u), which
has ordinary levels through 6G.
This proves statement 2 with
its literal J clause.

## 4. Retention

For two small representatives
which are marks, part 7 §4
forces equal indices and type.
Take the smaller left proof at
the parameters, apply statement 3
there and restore the common
name. For just one mark, the
other representative supplies
a literal small J. Apply statement
2 of this rank at the symbolic
mark using its actual small
parameter. This gives success
at i−1 in the ordinary system.
The assumed inclusion gives
success at i. Substitute the
small parameter for z in that
proof. This works also in the
extra system because every
ordinary template respects
substitution on rigid arguments.
We now have a literal small
J representative on both sides.

At unmarked J exposures or
these two literal J representatives
use statement 3 of smaller rank
at both children in a J proof.
At a context proof use just the
left pair and part 8 §2. Restore
the starting equality at H.
Prefix and extra raw-child
proofs likewise use the smaller
proofs on small children. Inert
or bare special heads cannot
give distinct classes. This
finishes statement 3.

Choose i₀ at least 200G+δ+1
and large enough for both inputs
to be small. Set H₁=i₀+2w+1.
At every H≥H₁ the 2w possible
successes admit an equal adjacent
pair between i₀ and H₁. Using
its upper i gives the assumed
inclusion. Thus statement 3
and ordinary completeness in
part 8 lower any comparison
of the inputs from H+1 to H.
Every full proof uses finitely
many rules, so H₁ suffices.
No question about z needs
to be decided.
