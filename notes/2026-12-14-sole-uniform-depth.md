# Equal offsets with arbitrarily long agreement

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-window-route.md) · ordinary result

There is **no depth depending only on the
four growth offsets and the number of slots**
that suffices for all [symbolic intervention
tests](2026-12-14-sole-uniform-window.md).
The two candidate expressions can agree
at every bounded projection of that depth
in both applications. Nevertheless all
letters constructed here have a uniform
βη decision on arbitrary input words.

## 1. The letters

Let θ substitute y for x and y² x for y,
simultaneously. Put

    B = (y² x) y,       D = (y y) (y³ x),     M = B D,
    W₀ = x,             W_{s+1} = M θ(W_s).

Here the powers are right combs. For each
n≥5 take the **single** letter

    P x y = x (y x V₂ W_n),         V₂ = (x x) (x y).

All equations and products in the proof
at n use this same letter, including for
the shorter W expressions. We shall use
the slot test at these parameters.

    d=3,   C=0,   A₀=1,   R=1,   G=2,
    j=u=i+1,     v=i+2.

To check the table, V₂ supplies Y at E
and neither mark at F. Initial y x gives
X at E. In M at F the operator B gives
X and operand D gives Y. No other mark
occurs in M at F. In M at E the innermost
y x in y² x and y³ x gives X, but there
is no Y. To check every copy introduced
by θ, write T=y² x. On the F assignment
the images y,T have numerical values 0,j,
exactly the E assignment. Neither image
contains a record there. On E the images
have values j,star, with just the mark X
inside T. There is no x x in W_s for any s.
Consequently on E a substituted θ(W_s)
can add high-high records but no new
positive mixed or zero-column maximum.
Indeed the new inputs are high or star.
Together with the calculation on F this
proves all the assertions, including
uniqueness of Y in W_n at F. The only
high-on-zero records on E have first
coordinate j.

The E test passes at the initial y x.
In F the part through V₂ has no mark.
Both marks are in the part through W_n.
The earlier F turn test fails at every
X terminal. For B itself one arrives by
two operator choices. For the other X
records recall that in θ(W_{n−1}) they
come exactly from y x on E. All such
occurrences in W_{n−1} are the operand
of another y. In B and D this follows
from the powers, and inside any θ image
every x is the innermost x of T.
Hence at F each new terminal is the
operand of the high numerical T, giving
the saturated count d−1.

For the [new F test](2026-12-14-sole-uniform-slot.md#f-row)
only Y is available since C=0. Its path
within the slot goes left at W_n, then
toward the operand D at the star operator
B. The latter is of type K(j,0) with g=0,
so s=d−2−g=1. The required E slot V₂
indeed carries Y. The unique remaining
comparison in §2 of the symbolic test is

    W_n(F)     against     the E source.

We use parentheses with a row name for
the value on its assignment. In the unary
application the same rigid argument r is
used on both sides. The candidate W_n(F)
is rigid.

## 2. The common beginning

Work up to equivalence, letting products
at all squares be ordinary. At a designated
S its opening is exactly that product.
The use of ordinary squares in place of
designated ones is valid even at the
proof ceilings in use. On a fixed syntax
tree replacing an S by its product gives
the same sort and prefix count. At a
product with rigid parameters the change
can be made in all copies since product
selection never inspects a rigid term.
At a stack or later root that is kept
opaque, both the symbol and the new
parameter copies are treated in the
same way. In particular a substitution
calculation on syntax may use the ordinary
product recursively. Expanding the extra
S occurrences only requires their own rules.

In F write the two inputs as the high
number i−1 and zero, with the high value
realized by n_{i−1} on the ground and
σ^{i−1} r in the unary calculation. Then
the θ images have values n₀ and the high
value j, so θ(W_s)(F) agrees with W_s(E).
Furthermore

    B(F) = (y x)(E),      D(F) = V₂(E).

Indeed the second equality gives σK(1,v)
on the ground and σU_v(r) in unary terms.
The first gives σK(j,0) and Z_{j−1}(r)
respectively. Consequently M(F) is rigid
and is exactly the second product of the
E opening. The two sides in question
therefore expose

    J(M(F), W_{n−1}(E)),       J(M(F), W_n(E))

up to the S convention just explained.

For the remaining comparison, start with
(a₀,b₀) the E inputs and set

    a_{t+1} = b_t,        b_{t+1} = b_t · (b_t · a_t).

These are the successive θ assignments.
Write M_t for M(a_t,b_t). The value b₁
is a nonstack since b₀ is high and b₀ · a₀
is a nonstack. Thereafter b_t for t≥2
is rigid. Every M_t is rigid. Indeed B_t
is b_{t+1} · b_t, with nonstack operator,
and M_t applies this rigid value to D_t.
All b_t with t≥1 are nonstacks in both
applications.

Thus at assignment t we have

    W_{s+1}(a_t,b_t) ≈ J(M_t,W_s(a_{t+1},b_{t+1})).

The two initial values have matching J
positions for n successive right steps.
On any earlier left choice they enter
equivalent subterms. At each depth below
n the two positions along the right path
are rigid. Hence no observation of §3 of
the symbolic proof at depth <n distinguishes
the candidates. This includes later-symbol
comparisons. To spell this out, the literal
root of the E source is current and the
candidate has J root. The further common
right path before depth n has J roots on
both sides. At a common left branch the
corresponding terms agree by the S equations
alone, so tag checks permitted at the
ceiling must also agree. In particular
the lower bound concerns the observation
test on the paired terms, not an arbitrary
procedure inspecting the syntax of the letter.

## 3. A separating path for the entire family

After n right choices the two terms are,
for k=n−1≥4,

    b_{k−1}    and    J(M_k,b_k).

Use the following small constants q.

| Comparison | q | b_{q−2} |
|---|---|---|
| Ground | 3 | b₁, a nonstack with one prefix |
| Unary | 2 | b₀=σ^j r |

For the first line, b₁ is n_j applied to
the nonstack σK(j,0), giving that single
prefix. For the second, b₁ is rigid.
In each case for t≥q we have

    b_t = J(b_{t−1}, J(b_{t−1},b_{t−2})),

since b_{t−1} is then rigid. Now use

    Rt^n L^{k−1−q} Rt Rt

from the original pair. All exponents
are nonnegative. The left choices take
b_{k−1} to b_q. Its two right choices give
b_{q−2} with the stated positive count.
On the other side put l=k−1−q.

* At l=0 two right choices from J(M_k,b_k)
  give J(b_{k−1},b_{k−2}), rigid.
* At l=1 two right choices from M_k
  give the right child of D_k, which
  is b_k · (b_k · (b_k · a_k)), rigid.
* At l=2 two right choices from B_k
  give the right child of b_k, rigid.
* At l≥3 the first three left choices
  give b_{k+1}. The remaining l−3 lead
  to b_{k+4−l}=b_{q+5}. Its two right
  choices give b_{q+3}, rigid.

All positions before the final comparison
along these particular paths are rigid.
The final positive count contradicts
equality on both applications, uniformly
in r. The calculation uses the exposed
children themselves and no observation
inside a formal hole. Since ordinary and
designated squares agree under projections,
the mismatch is also a mismatch on the
specified products.

Thus depth 2n suffices, but any fixed depth
eventually fails on this same family. Apply
the slot proof with this extra exclusion
to obtain the decision. The integer n
can also be read from the letter by counting
the leading displayed recursions by matching
the finite schema, or just search the family
up to the number of leaves. This example
refutes a constant observation bound for
fixed offsets. It leaves open a bound in
terms of the whole syntax, as well as the
[general problem](../research/questions/Q005.md).
