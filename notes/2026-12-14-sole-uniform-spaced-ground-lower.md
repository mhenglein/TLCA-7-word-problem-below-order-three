# Lowering a floor in the ground comparison

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 2](2026-12-14-sole-uniform-spaced-ground-read.md) · ordinary proof, part 3

Use part 2 at a fixed ordinary bound
B and ceiling H. Set

    w=h+2,    δ=w+10,    i=N+δ≤H.

Take N sufficiently large at B,
including all tests at floor N−1.
In particular take i−1 above B′
from part 2. All claims are
uniform in H. Small means in T_i
of part 1. A representative here
is always modulo ≡.

## 1. Intermediate positions

Consider a list of N layers on
a nonstack σ^p Φv for plain rigid v.
It has dN left steps to Φv. No
proper intermediate position
can agree with a mark E_j or G_j.

For E_j the right child would have
to be n_j. But every observation
on the walk is a nonstack or a
stack through max(N−1,h).
Indeed each layer has a nonstack
second input. A stack value in
a slot comes only from the stack
assignment or a right comb of zeros.
The first product on the spine
has such an operand or a nonstack
operand, and with positive operator
count its exposed right child
is rigid. Here j>i−w>N.

For G_j a run would start at a
positive position. Its mandatory
zero at offset d−2 contradicts
the zero-free part through block
N−2 unless there are fewer than
2d steps remaining to Φv. In the
latter case apply the bounded shift
test of part 2 at Φv against that
run, with displacement through 2d.

These conclusions also apply
starting with the list from layer
one, leaving N−1 layers. Every
position on that shorter walk
before the endpoint is a proper
intermediate position above.

## 2. Equality

For expressions x,y with bound B
in either syntax,

    Φx ≡ Φy   implies   Φ′x ≡ Φ′y.                       (1)

First use plain syntax. Induct
on the size of an actual common
reduct. Allow B′ for a pure side
as in part 2. At two pure terms
keep the entire original equality.
Stacks require literal identity,
and positive prefixes go to the
smaller stripped comparison.
At a raw term both must be raw.
An inactive K, or one surviving
in the common reduct, determines
the original two stack indices
and hence both symbols literally.

For the other raw comparisons
put b=I_c(v) at R_c(v). The
actual openings have N layers
on Φb. Following F through
these layers forces their end
values to agree, including their
sort and any prefix count.
For two stack ends we have c=0
and literal identity. Otherwise
write b=σ^p z. We have a proper
common subreduct of the stripped
ends by following dN left steps.
More explicitly a common J reduct
allows all these choices through
literal J's except possibly at
the first product in the last
layer. There use its parameter
subreduct if a Q or S survives.
If U₀ survives at the start,
take its parameter subreduct and
use the same argument on N−1
layers from layer one. This gives
a smaller witness in all cases.
The two z belong to plain syntax
at B. Apply induction, restore
the common p and use congruence
on the N−1 remaining layers at
the new floor. K activations
needed in the comparison remain
available, since a G decreases.

At other rigid roots use a
surviving name literally and
induct on its parameter when
present, or take the actual
children of the two J exposures.
A surviving Q identifies its
index by the gap between B′ and
N. Activated mixed K remain
active since an E decreases.
Part 2 gives literal specialization
and preserves the induction bounds.
This proves (1) in plain syntax.

For extended syntax repeat the
induction, using its own B′ and
the already proved plain assertion
at the required fixed bounds. A
Y can only meet Y. Using F through
the N−1 layers gives equality of
the end images. Use plain (1) on
those ends and rebuild the layers
from one at the lower floor. A
raw term need no longer meet a
raw term. Instead its exposure
is the context A*(n₀,ΦY(b))
with the same b as above. It
specializes literally at both
floors. At a surviving U₀ take
its parameter ΦY(b) directly.
A surviving K still gives literal
identity. These cases use that b
in a raw term is plain. All other
cases are unchanged, proving (1).

## 3. Small representatives

In either syntax at bound B,

    Φx has a small representative
       implies Φ′x has a representative in T_{i−1}.       (2)

For raw and Y cases which expose
against an unmarked small term,
the new representative may be
taken to be a literal J. For raw
it can then have all the first
d left positions, including the
one at depth d, represented in
T_{i−1}.

Again induct on a common reduct.
At any marked opposing term
use (1) against its symbolic
expression K(1,h_{j−N}) or
R_{j−N}(n₀). No special conclusion
on the new representative is
needed here. At a pure term take
the original expression and at
a stack use its literal index.
At a positive prefix apply induction
and restore the count. With an
unmarked opponent a nonraw root
other than Y uses the actual
children or the surviving parameter
as in (1). The opposing children
are small. A surviving Q index
is through i and decreases if
special. At a surviving K the
literal indices suffice.

For an active raw and unmarked
opponent use the end b of §2.
For Y use its plain operand b.
If Φb is a stack its index is
through i by the consecutive F
bound in part 1. It is therefore
through i−1 at the new floor.
Rebuild the shortened list on
this stack. In the innermost
layer both positive stack inputs
are through i−1 if the end is
positive. At a zero end all
indices are through N+h+1≤i−1.
The other layers on nonstacks
preserve the bound.

At a nonstack end follow the
left walk of §1. The opposing
walk stays small by §1 and
unmarked closure. For a surviving
U₀ at the raw start use the
small parameter and start with
layer one. A surviving K at the
raw start requires special care
if c>0. In that case **both**
literal indices are through i,
so after the shift use the K
itself. If its opening is needed
for the stronger conclusion it
is still unmarked at i−1 when
it was unmarked at i. A positive
second index has the two-positive
bound of part 1. A zero second
index at an unmarked K gives
the same bound through i−1 by
the margin w. This also gives
the first d steps since the
outermost layer is on a rigid
value.

In the walk case take the smaller
common subreduct at the stripped
end, using the possible surviving
last Q or S just as in §2.
Apply induction there, then
restore the prefixes and rebuild
the shortened lists. Only layers
on nonstacks are needed. They
preserve T_{i−1} by part 1 and
give a literal J. In the raw
case the outermost layer on its
rigid second input gives literal
J's through its first d steps.
This proves (2) with the stated
strengthening. In particular at
a **mark against a literal small J**
one obtains a literal J again.
For G use the raw proof and for
E use (2) on both children of
the symbolic opening.

## 4. Restoring a short context

Use the unary contexts f consisting
of Q, Z, S, U and the intermediate
positions of the compiled U on
its d-step literal path. The
length k to the parameter is
one through d. Suppose a plain
nonraw expression x satisfies

    Φx ≡ f(v).

Then

    Φ′x ≡ f′(L^k Φ′x),                               (3)

where f′ is f except that an
outer Q_t with t≥N is changed
to Q_{t−1}. Indeed follow the k
steps from x. At the first raw
term open its layer at n₀ on
Y(b). The remaining steps are
within that layer, including
the possibility of reaching Y
exactly. Thus the endpoint is
the image of a single extended
term z at both floors, using
the ordinary bound B+d(h+1).
Each K needed stays active.
This endpoint construction also
works when starting at an active
raw term.

For Q_t the length is one, so
the endpoint is plain. Its
index t is read from Φx by F
twice. By the consecutive F
calculation in part 2 this index
is through B or at least N.
Write the latter as a special
index. Thus f(z) in all cases is
extended syntax at a fixed bound,
including for a residual U whose
template adds only low ordinary
indices. Its two images are the
contexts f and f′ on the respective
endpoints. Apply (1) to x and
f(z), proving (3). All enlarged
bounds in this section can be
chosen before the tests of part 2.
For example for a walk of length
d and two further openings add
(d+3)(h+2) to its starting bound.
