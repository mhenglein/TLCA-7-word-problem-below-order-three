# Reflecting a proof without increasing rank

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 7](2026-12-14-sole-uniform-spaced-unary-read.md) · ordinary proof, part 8

Use the systems of part 5
and exclusions of parts 6–7.
Use ≡ at H and ≈ at H+1,
keeping any extra ceiling fixed.
Take N≤H with the previous
bounds. The target of Φ_r can
be either system and r is any
rigid parameter there. The
source is the extra syntax over
ordinary terms, with the indicated
new extra ceiling. In particular
r can contain its own ambient
special symbols.

## 1. A fixed ceiling

For x,y in D_B,

    Φ_r x ≡ Φ_r y  implies  x ≡ y
    with extra ceiling H−N.                            (1)

Use induction on a common reduct.
Two pure terms have the same
ordinary proof. If one term is
nonpure, so is the other by
part 6 §2. A special h_c requires
that identical value. An ordinary
prefix on a nonpure stripped
part would give a return to r,
and a pure term is excluded
already. Ordinary prefixes use
the smaller stripped comparison.

At nonraw rigid terms compare
the actual children under J
or use the parameter of the
same surviving ordinary name.
Nonraw exposures available in
the image have literal symbolic
exposures at this ceiling. This
includes an active W, whose
index satisfies c≤H−N. The
children remain in D_B. At a
surviving U an image of W_c
could only meet the same W_c.
Against an ordinary U the
parameter would either be
nonpure, contradicting nonreturn,
or the whole ordinary name
would have to be pure of
level at least N.

At a raw image the other side
is raw by part 6 §4. A surviving
Z or S forces the identical
raw form. At common J the
right children are N layers
on the images of the raw
children specified in part 5.
Each layer is a literal J with
the previous input on the
right, so F taken N times
gives an actual proper common
subreduct for those images.
The symbolic children are in
D_B. Use induction and then
the raw-child equality of
part 5. An opening at a zero
operand is available at the
new separate ceiling because
N+c≤H. This proves (1).

In particular (1) allows
replacement of r by z and
lowering of N by one, by
specialization back into the
ordinary system. A special
ceiling can always be raised
without losing an equality.

## 2. Ranked proofs

Use the [rank rules](2026-12-14-sole-uniform-unary-rank.md#1-proofs)
with the present uncompiled U.
On classes at H use identity
at rank zero. Allow matching
J exposures at H+1 on the
two pairs of children, matching
ordinary prefix counts on
the stripped pair, and two
raw terms with operands on
their raw children. Charge
one above the maximum premise
rank. Finally allow the same
ordinary unary context f
on two parameters, charging
the remaining length q above
the parameter rank. Use the
contexts of part 7. At a free
ordinary unary name at H+1
allow only its direct parameter
step with q=1 in this last rule.
Residuals of U are allowed
when the U is active at H+1.
The final Q or S on its path
is always active.

These proofs give ≈ by
congruence and exposure. In
the ordinary system every ≈
has such a proof by induction
on an actual common reduct.
In the extra system we do not
need completeness. At newly
active ordinary names the
larger exposure gives child
classes well defined modulo
≡ because the old free name
determines its parameter.
A nonempty left walk at J
exposures from distinct classes
gives strictly smaller rank,
keeping the remaining context
as in part 4. At a context
proof, equality at H after
one such left choice implies
equality at H before the
choice. Indeed the remaining
residuals lead to the parameters
using rules available at H.
If starting with a newly active
U, only the initial step needs
H+1.

## 3. Transfer

For x,y in D_B, or both pure
without a level bound, a proof
of rank n on Φ_r x and Φ_r y
gives a proof of rank at most n
on x,y with the **same ordinary**
ceilings and new extra ceiling

    H+1−N.                                             (2)

Induct on n. At identical classes
use (1) and increase the separate
ceiling. At two pure terms use
the same last rule. Child pairs
are pure. In a context rule
obtain pure representatives of
the parameters by the q choices
or free step on the two pure
terms. The original identities
at H with f on those parameters
still hold in ordinary syntax
by common reduction. Transfer
the smaller proof and restore f.

Otherwise both are nonpure by
part 6. Special values require
literal identity. At prefixes
transfer the stripped proof.
At two nonraw rigid roots use
the actual symbolic exposures
at a J rule and transfer the
two smaller child proofs. A
required W has c≤H+1−N.

At a free ordinary unary rule
use its literal root and smaller
parameter proof. A W or raw
giving that free unary name
would require the identical
symbolic name by the same
argument as for surviving names
in §1. It therefore cannot give
distinct starting classes.

Consider an f proof with q
exposures at H+1. Until a raw
position each side has literal
symbolic left choices. A raw
before reaching the parameter
must be last by part 7 §3.
A pure position on the other
side cannot meet it, by the
absolute level bound after
entering pure syntax through B.
A nonpure nonraw position
cannot meet it by part 6 §4.
Thus both parameters are r
modulo ≡, since taking the actual
left choice at those raw images
gives r even when newly active.
This would give identical classes.

Without such a raw position,
part 7 §3 supplies nonpure
symbolic endpoints s,t in D_B.
The actual presentations imply

    Φ_r x ≡ f(Φ_r s),      Φ_r y ≡ f(Φ_r t).

Here f commutes literally with
specialization, even for a
residual of the uncompiled U.
Both f(s), f(t) belong to D_B.
Any large ordinary levels added
by f are on the nonpure parameter
by part 5. Use (1) and raise
the separate ceiling. Transfer
the smaller parameter proof
and restore f with the original
charge.

It remains to treat a J proof
at raw images. Both must be
raw by part 6, and both raw
children are available in (2).
The right proof is smaller and
compares N layers on the images
of those children, say b′,c′.
F recovers the end values up
to ≈. Stacks or special values
force identical symbolic ends
by part 6. Otherwise write
b′,c′ with a common ordinary
prefix count p on symbolic
rigid terms. The right proof
gives a proof on the two stripped
images by dN left choices.
If the right classes differ
the rank decreases strictly,
so after transfer one can
restore p in at most one step
within the right proof rank.
If the right classes agree,
the ends agree at H by F and
(1) applies to the whole ends.
Thus the raw-child rule adds
just one to a rank at most the
original right proof rank.
This proves (2).
