# Storing one layer on its two arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-layer-route.md) · ordinary argument, part 1

Consider one letter

    P x y = x A,     A = y V₁ … V_{d−2} e f,

where (e,f) is either (x,y) or (y,x).
Each V is an arbitrary application tree
on x,y. Assume d≥5, or d=4 and V₁ is
**not** a right comb. A leaf is a right
comb, and the other right combs are
applications with left child a leaf and
right child a right comb. The extra
condition at four slots is only used to
expose both arguments.

We will bound stack and prefix growth
**at once**. The ceiling below has just
four kinds of relevant questions. This
avoids a preliminary restriction on pairs
of large positive indices. The only
previous decisions used will be [C121](../research/claims/C121.md)
and the [finite lemma](2026-12-14-sole-uniform-spines.md)
at the end.

## 1. The ordinary syntax

A value is a stack n_j or a nonstack
σ^p u, j,p≥0. Here u is rigid, and
σ⁰u=u. Use σ n_j=n_{j+1}. Rigid terms
are

    J(u,v)        u rigid, v a value,
    B(a,b)        a,b arbitrary values,
    z             optional inert rigid constant.

Additional inert rigid constants are harmless.
In products D(q,l,t,v) put X_k=n_k
if q is absent (written –), otherwise
X_k=σ^k q for rigid q. Use the finite list

    D(q,t,t,v) = v,
    D(q,l,t,v) = B(X_l,D(q,l+1,t,v))      (0≤l<t).

In particular every nonempty list is rigid.
Define the products literally by

    n_i · v      = σ D(–,0,i,v),
    (σ^p u) · v  = J(u,D(u,0,p,v)).

Write A(a,b) for evaluation using these
products with x=a,y=b. The only equation
in the full system, oriented as shown, is

    B(a,b) → A(a,b).

Put C=y V₁ … V_{d−2}. Then C(a,b) is
always rigid. Indeed a product resulting
in a stack gives a positive stack. Such an
operator yields a singly prefixed rigid
term at the next product. A nonstack
operator gives a rigid term. Thus three
products suffice. At d=4 the only risk
would be a stack after the first product,
requiring b=n₀ and V₁(a,b) a stack.
No tree with a nonleaf operator can
give a stack, by the same product test.
Consequently the opening is literally

    J(J(C(a,b),e(a,b)),f(a,b)).                       (1)

In particular both original arguments
occur unchanged. Every word evaluates
finitely, with P interpreted by n₀.

For exactness, σ is application of P,
n_i is the right comb P^i P, J is
application, and B(a,b) represents the
actual tree A on representatives of a,b.
Induction on operator prefixes verifies
the products on words up to weak
conversion. Each step removes one P by
(P u) v → u A(u,v), inserting one B
layer, until the operator is P or
rigid. Thus the equation is valid.
Conversely the products respect the
congruence since reductions preserve
stack indices, prefix counts and the
rigid sort, and the lists use only
fixed constructors on rigid parameters.
The same one-layer identity in the
products, using the B equation, validates
the weak step. This proves both directions
for weak conversion, hence for βη by
[C121](../research/claims/C121.md).
There is no normalization hypothesis.

## 2. Special arguments

Let h be the height of A, leaves of
height zero. A **level** is a stack
index or the entire prefix count of
a nonstack. Include levels anywhere
in a term. We will use the ordinary
system and the following auxiliary
system, called the separate system.
There are two versions, G for a stack
and U for a prefix. Add to the ordinary
syntax

    h_c        a new value, c≥0, with σ h_c=h_{c+1},
    R(v)       a rigid term on an arbitrary value.

These have no ordinary level of their
own beyond zero. Inspect the operand
of R for levels. Use no rules for
these two constructors. The new
product at a special operator is

    h_c · v = σ R(I_c(v))     in G,
    h_c · v =   R(I_c(v))     in U,

where I_c(v) nests B(h_k,–) on v
for k=c−1,…,0 in that order.
For all other operators keep the
formulas, with n₀ · h_c=h_{c+1}.
Use (1) in the separate system too.
After one product the extra possibility
h_c gives a nonstack at the next
product. In the four-slot test the
first product cannot be h_c since
a non-right-comb V₁ gives neither
a stack nor a special value. This
proves (1) also here.

For a floor N≥2 specialize an expression
of the separate system into the ordinary
system, or into any separate system.
In the latter case the new symbols in
the **source** are distinct from the
ambient symbols. Denote the map by Φ.
In U choose any rigid parameter r
in the target system. Use

               h_c               R(v)
    G          n_{N+c}           D(–,0,N,Φv)
    U          σ^{N+c} r         J(r,D(r,0,N,Φv)).

Keep ordinary constructors. These
maps commute literally with products.
For a special operator the first N
layers of the resulting list have
the remaining c layers as ΦI_c.
All other cases use the two ordinary
formulas, including the prefix on
a special value. In particular
every B opening specializes literally.

## 3. The ceilings

Fix H≥0 for ordinary levels. All B
rules are active except

    B(n₀,t), B(t,n₀)

with t an ordinary stack or nonstack
of level **greater than H at the root**.
In the separate system, for t=h_c use
a second ceiling ℓ≥0 and activate
exactly c≤ℓ. When comparing H and H+1
keep ℓ fixed. With N+ℓ≤H both
specializations preserve equality at H,
on any r. This uses the sort tests
and commutation just proved. In particular
a triggered special equation can only
require an ordinary level N+c≤H. A
nonempty list has a rigid root.

Every system here admits finite common
reducts for equal terms. For example
use parallel steps, reducing children
in parallel and optionally opening the
root afterwards. At B the availability
is unchanged by reducing the arguments.
For fixed stack indices, special values
or nonstack counts the opening is
a fixed context on the stripped rigid
terms. Two parallel steps join by
induction, reducing each copy of each
argument to the common result, opening
a surviving root if the other side did.
The reflexive transitive closures of
ordinary and parallel steps agree.
In particular at an exposed J the two
children of the literal exposure reduce
to the corresponding subterms of a
common J reduct. A surviving B, R or
prefix gives common subreducts on its
arguments. R cannot join a J or B.

Write L for the exposed left child
when a literal J or active B is
present. Write F for the last slot,
defined by

    F(J(l,v)) = v,     F(B(a,b)) = f(a,b).

Write E for the preceding slot, by

    E(J(l,v)) = F(l),  E(B(a,b)) = e(a,b).

Leave undefined choices undefined,
including F at R or z. Use X,Y for
the slots in x,y order. These are
operations on equality classes
because of (1) and the common reduct
property, **including at inactive B**
for E,F. Where defined X,Y always
take literal proper subterms, and
preserve every level bound. L has
this property at classes with a J
and no B representative. At an active
B it can go to a new term.

## 4. Three simple bounds

Let T_i consist of terms of ordinary
levels through i everywhere, ignoring
the special indices. Set w=h+2. For
large i≤H mark the four types

    B(n₀,n_j),   B(n_j,n₀),
    B(n₀,σ^j u), B(σ^j u,n₀)      (i−w<j≤i).

1. Every unmarked active root in T_i
   exposes with children in T_i.
   In general an opening on levels
   through m adds only levels through
   m+h. Indeed all list entries stay
   within the input levels. The only
   increase above one in a product
   is via a zero operator. A nonleaf
   cannot supply zero. With no zero
   assignment there is therefore no
   increase above max(1,m). With one
   zero the width w suffices. With
   one special assignment and the
   other zero, new ordinary levels
   stay through h, since any prefix
   on the special value stays special.
2. In the separate syntax call a term
   **pure** if it contains neither h_c
   nor R. For b≥h write D_b for the
   terms in which every pure subterm
   belongs to T_b. At a nonpure B
   in D_b the entire body stays in D_b.
   In particular a nonpure prefixed
   argument may have arbitrarily many
   ordinary prefixes. Every newly
   inserted prefix on its stripped
   term is still nonpure. Any literal
   stack input is pure. With no zero
   the other new pure pieces have
   levels at most max(1,b). With
   one zero at a nonpure B the other
   assignment is nonpure. A product
   with a nonpure input remains
   nonpure, so pure subtrees
   computed from the assignments can
   then use only the zero. The prefixes
   and stacks from that source are
   bounded by h. In these checks B
   and J combine levels by maximum.
3. From an ordinary proof with a
   ceiling H and inputs in T_H the
   forward reductions stay in T_{H+h}.
   This follows from the same product
   test, since an active opening using
   a zero has both **root** levels
   through H. Interior levels of a
   rigid argument are only copied.

We next show how to [recover the special
arguments](2026-12-14-sole-uniform-layer-reflect.md)
in an equality.
