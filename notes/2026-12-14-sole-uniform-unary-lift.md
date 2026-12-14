# A long prefix on an arbitrary parameter

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-unary-lift-route.md) · ordinary argument, first part

Let P x y=x A with A=y x V₂ … V_d,
d≥3, all V arbitrary. Use the [two-square
presentation](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself).
Keep a **fixed finite ground restriction**
and all unary equations. More precisely,
fix the following data.

* Keep finitely many K equations. Treat
  every other K as inert. Use a finite
  upper bound b on stack, K and Q indices.
  Include the indices in all retained K
  openings and require b≥2h+2 where h≥1
  bounds the heights of the V. Thus
  forward openings never exceed b on
  these indices. Do not bound U,Z,S or
  nonstack prefixes.
* Let H be an extra rigid inert constant.
  Compute fixed expressions from H and
  the ordinary constants by multiplication
  in this presentation. For words on P,H
  start at n₀,H. Choose b large enough
  also for the finite input calculations,
  including any intermediate pure stacks.
  All comparisons are in the stated
  presentation with H absent after
  substitution.

**Claim.** For a fixed pair of words on P,H
there is an effective threshold N₀ such
that for all N≥N₀ and all rigid r in the
specified system,

    s[σ^N r/H] ≈ t[σ^N r/H]    iff    s[H] ≈ t[H].

Brackets here mean evaluation by products.
On the right H is inert and rigid. The
parameter r on the left may have arbitrary
size and arbitrary unary indices. One
may increase b first by the fixed heights
of the input words since new stacks in
a product with two nonstacks are impossible.

The claim concerns full unary equality
over the **same** retained K equations.
It does not discard those equations,
or assume a decision procedure for them.
It strengthens [finite observations](2026-12-14-sole-uniform-marker.md).
Unlike the [large stack proof](2026-12-14-sole-uniform-lift.md)
we now have a nonstack as the high
quantity. The problem is that while
one follows it through auxiliary terms,
other unary labels may increase without
bound, even on terms still containing H.

We give the symbolic products and bounds
here. [Part two](2026-12-14-sole-uniform-unary-return.md)
separates a high occurrence from bounded
terms and excludes returns to r.
[Part three](2026-12-14-sole-uniform-unary-equal.md)
recovers the original comparison from
an actual common reduct.

## 1. A high nonstack

Use the notation D(q,l,t,v) of the
[delayed formulas](2026-12-14-sole-uniform-window.md#1-products-with-a-delayed-layer).
All nonempty delays give rigid values.
Use Z(m,u) to mean Z_{m−1}(u), m≥2.
In the ordinary system write

    C_m(u,v) = (σ^m u) · v,      m≥2.

This is a rigid term exposing
J(u,D(u,0,m,v)), including the case
v=n₀ where the root is Z(m,u).
When writing a projection from it
we always use its actual exposure.

Add symbolic values h_c, c≥0, representing
σ^{N+c} r. These are nonstacks. A prefix
gives h_{c+1}. In addition to ordinary
rigid constructors with symbolic children
allow the following rigid terms.

    R_c(v)   on any symbolic value v,
    T_c      for a designated square,
    W_c      for a zero layer.

Call R_c(v) and T_c **raw**. Give the
following map Φ to ordinary values.

    h_c     ↦ σ^{N+c} r,
    R_c(v)  ↦ C_{N+c}(r,Φv),
    T_c     ↦ S_{N+c}(r),
    W_c     ↦ U_{N+c}(r).

It is literal elsewhere. A term is pure
when it uses none of the four new forms.
This use of raw and pure is local to the
nonstack proof. The high stack of the
ground proof is not used here.

Keep ordinary multiplication and A*
with these changes.

1. A high operator h_c on any v gives
   R_c(v). In a designated y y with
   y=h_c use T_c.
2. An ordinary positive stack n_t on
   h_c gives σW_c if t=1. For t>1 use
   σU₀(D(–,1,t,h_c)). A zero operator
   adds a prefix as usual.
3. For an ordinary nonstack operator
   σ^p u on h_c, including p=0,
   use J(u,D(u,0,p,h_c)).

Use ordinary openings at all ordinary
symbols. The other rules are

    W_c → A*(n₀,h_c),
    T_c → R_c(h_c),
    R_{c+1}(v) → R_c(A*(h_c,v)).

R₀ is free. Write I(l,t,v) for the
layers with first inputs h_k for
k=t−1,…,l in that order, empty at
l=t. Raw roots therefore reduce to
R₀(I(0,c,v)), using v=h_c at T_c.
Only the W rule gives an exposed J
among the new rules, and its first
product is R_c(n₀). From W_c there
are d−1 left choices to this product.

These are finite computations. For the
third product clause each layer with
a high second argument can use a high
operator directly. Recursive calls with
an ordinary prefixed operator on the
high input decrease its count, and
applications on two ordinary nonstacks
use the previous maximum and sum order.
The layer on a positive ordinary stack
and h_c uses smaller stack indices on
nonstacks or the direct clauses. When
a high operator meets a stack there is
no further mixed call. All other layers
use the earlier product inductions.

**Commutation.** For N≥2 specialization
by Φ commutes literally with products,
A* and every nonraw opening. Use the
three high clauses against the delayed
formulas, and the ordinary product
inductions elsewhere. In particular a
square at a high second input maps to
the actual S name, and the first product
at W maps to the actual Z. No nonraw
opening uses the unrecognized value
of a parameter. A raw image exposes

    J(r,D(r,0,N+c,Φv))

where v=h_c in the T case. Decreasing
to index zero preserves that exposure,
since the end after N layers is precisely
ΦI(0,c,v). At c=0 this end might be a
stack or a prefixed nonstack.

## 2. Interpreting the variable

Write Ψ for decoding into ordinary terms
with H inert rigid. On ordinary constructors
go literally. Use

    h_c     ↦ σ^c H,
    R_c(v)  ↦ (σ^c H) · Ψv,
    T_c     ↦ (σ^c H) · (σ^c H),
    W_c     ↦ U_c(H).

Every symbolic rigid term remains rigid.
The symbolic product decodes to the
ordinary product up to equality. The
only change of square convention needed
is that T_c supplies the ordinary square.
It is equal by the S rule for c>0 and
is the actual ordinary product at c=0.
The special left stack clause at t=1
gives the required U_c. The ordinary
operator on h_c uses the same delay
on a nonstack, including when c=0.
All tests and recursive calls in these
checks use just sorts and prefix counts
as above. Thus A* also commutes up to
equality. The ordinary root openings
and the W and T rules respect this
interpretation. For the raw decrease
use the identity

    (σu) · v ≈ u · A*(u,v)

on the nonstack u=σ^c H. It needs
only the unary rules. This proves that
symbolic joinability implies equality
after Ψ, and that evaluating a word
at h₀ then decoding gives its value
at the inert H up to equality.

For use in the converse, one can also
interpret any ordinary expression on
the inert H directly after changing
H to σ^N r. Here is the precise map.
Send H to that value and other constants
to themselves. Use ordinary prefixes
and send J(a,v) to the product of the
two images. At a unary name on a rigid
parameter other than H use the same
symbol on the image of its parameter.
On H itself use

    Q_t(H) ↦ C_{N+1}(r,n_t),
    Z(m,H) ↦ Z(N+m,r),
    S_p(H) ↦ S_{N+p}(r),
    U_p(H) ↦ U_{N+p}(r).

All rigid terms other than H still
give rigid terms. The inert H can
only agree with itself, so equality
in a unary argument respects this
case distinction. This map respects
products and equations up to equality.
For details, a rigid operator H is
handled by the definition at J. At
σ^p H on v with p>0 apply the nonstack
identity above p times, inserting the
layers with operators σ^{N+p−1}r
down through σ^N r. In the direct
cases at a right stack the Q and Z
images already give the required
products. At a positive stack on the
left the final layer on σ^p H has
exactly the stated U image. In a
designated square the ordinary product
at p=0 and the S name at p>0 both
give the required equality. Elsewhere
the product formulas are unchanged,
and induction in the product computations
gives commutation also in the inserted
layers. The U and S equations on H
now follow from their openings, and
the Q and Z equations use the same
nonstack identity. K openings are
unchanged since they are pure. These
checks prove the implication from
inert equality to substituted equality
without adding any ground rule.

## 3. A bound on pure subterms

The **level** of an ordinary term is the
maximum over all its subterms of

* the prefix count of a nonstack,
* p in U_p or S_p,
* m in Z(m,−),

with default zero. Stack, K and Q indices
are controlled by b. E_j consists of
ordinary terms of level ≤j. In symbolic
terms use instead the set D_B of terms
all of whose **pure subterms** have
level ≤B. A pure member of D_B lies in
E_B. The level of a label on a nonpure
parameter can be arbitrarily large.
In particular E and D here denote
sets, unrelated to the column names
and the four-argument delay.

Here are the product bounds needed below.
Compute g≥2 large enough to cover all
levels in the fixed K bodies and the
small allowances. For example take
the maximum of those levels and
100(b+h+d+3)². At the opening of an
ordinary unary name of index p on
an opaque rigid parameter z, counting
Q as index zero, we have

1. new levels are at most max(g,p+g),
2. every new level >g occurs directly
   on z.

For a prefix this means σ^l z and
for a label the bare parameter z.
These assertions concern the template,
before counting anything in z.

For U and Z labels this is [the
two-square table](2026-12-14-sole-uniform-both.md#4-the-unary-table)
including the small cases. We spell out
the extra verification for **prefixes
and squares**. With two nonstacks each
nonleaf result is rigid. The only large
prefixes used are those of an input or
shortened copies with the same stripped
part. The designated S uses the actual
second input. Induction on maximum and
sum of counts proves the bounds also
within the inserted layers. With one
positive stack, nonleaf nonstacks have
at most one prefix. The positive layers
of a mixed product continue this estimate,
including the final U name on the current
input. In the opposite order the layers
with a positive stack on the right can
decrease the left prefix, always on the
same stripped part. At zero, a numerical
chain of the zero variable can add at
most h+1 prefixes to a high input with
no change of stripped part. On any
other nonstack the chains start with
at most one prefix at a product and
add at most h+1. In the F orientation
the first spine product adds one to
the high input. The additional layers
on two nonstacks preserve the bounds.
This accounts for all ordinary openings,
including S itself.

Consequently every exposed child of
a nonpure nonraw member of D_B remains
in D_B, provided B≥g. At its ordinary
unary root the parameter is nonpure,
so a new level above g would be on
that parameter. At W_c one uses a
high input h_c throughout the numerical
chains, hence there are no large ordinary
pure levels. The same closure holds for
the new raw reductions. To check I use
one layer with a high first input and
arbitrary second input. With a stack
the only large numerical values can be
high, and pure nonleaf counts are bounded
by the slot heights and the ordinary
positive mixed bounds. With a nonstack,
ordinary large counts are copied or
decreased on the same stripped part,
and the S rule does not increase them.
Thus even a pure second argument of
level exactly B is allowed. The I layers
have rigid result and retain high syntax
since their first product uses h_k and
products do not erase inputs. In this
last statement a stack incorporated in
an index or a marker incorporated in
a special symbol is counted as used.

All nonpure nonraw rigid terms that
expose a J have at least one nonpure
child. At an ordinary unary name use
its path to its parameter, and at W
the product R_c(n₀). Subterms of D_B
and ordinary prefix stripping also
preserve D_B. For a word evaluated
at h₀ we can compute a sufficient B
just by reading its finite value.

## 4. Observations along a bounded number of turns

Use L for the left choice and Rt for the
right choice at an exposed J, stripping
prefixes at each step. To avoid confusion
with L write M for the larger level bound
used below. Include inert K as stopping
points. We use two bounds on a path of
any length with at most a given number a
of right choices.

1. From a term of E_j, j≥g, all positions
   and traversed children including their
   prefixes have level ≤j+(2a+1)g.
2. Suppose instead that every level >j
   is directly on a rigid member of E_B,
   for some fixed B≤j. Then every level
   >j+(2a+1)g on this path is still directly
   on a rigid member of E_B.

Here and below we use literal left and
right projections on syntax, opening the
root when needed. The observations and
the resulting classes themselves depend
only on equality.

For a single right step the cost g in
either bound follows from §3. A level
above the new bound is old or was made
on the very parameter of a label already
above the old bound. For a whole left
walk the cost is again just g. In literal
syntax take a subterm at J. At S,Q,Z
go straight to the parameter. At U the
successive left children are pieces of its
one opening until the first product at
which the parameter is the left child.
The latter product is a J, a Q or a Z.
Taking that left step uses only the
parameter. Thus the g allowances do
not accumulate during a left walk before
K. On opening K start again in E_g.
Any number of subsequent K visits is
therefore covered by 2g. Alternating
these estimates proves both assertions.

Take B≥g large enough also for P′ of
[the high return lemma](2026-12-14-sole-uniform-turns.md#4-two-observations-in-the-unary-system)
and for the inputs. Use

    k = B+6g,    M = k+3g+5,    N ≥ M+20g+10.

For any m≥k+2 the following projection
will be used repeatedly. From C_m(u,v)
or S_m(u) take

    Rt L^{d(k+1)−1} Rt.

It gives σ^k u, independently of v.
The right delay has a rigid second input
at all layers through k. Thus each layer
takes d steps through literal J nodes,
the last with right child σ^l u at
layer l. From U_m(u) first take d−1 left
steps to Z(m,u) and apply the same test.
One may replace k by any number in [0,m−2].
In particular a raw image or W image has
this test at N−2, which is too large for
any member of E_M even after four other
right choices, by the first observation
bound.

We will use the [no high return
lemma](2026-12-14-sole-uniform-turns.md#4-two-observations-in-the-unary-system)
also for a varying number of left steps.
No class r can reach itself by any number
of left steps followed by a right step
with count >B and stripping. Also, no
periodic left trajectory can contain a
C_m(r,v) or S_m(r) with m−2>B, since its
classes recur after entering the fixed K
list. Accordingly, if two left walks from
the same class end at r and the **last
predecessor of the longer** has such a
projection, their lengths must agree.
Indeed unequal lengths put that last
predecessor on the periodic part.
These consequences only need that the
predecessor has the test at some count
above B.
