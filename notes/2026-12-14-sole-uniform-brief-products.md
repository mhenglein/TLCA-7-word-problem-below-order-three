# Whole products with short bodies

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-brief-counts.md) · ordinary proof, part 2

Fix any of Two, One and Comb in
part 1. We construct an infinite
equational presentation first.
Every particular product and
right side is computable. We then
give a sufficient numerical test
for finite closure, always met in
Comb. It uses the same high-level
calculation as the [longer lists](2026-12-14-sole-uniform-leaves-bounded.md).

## 1. Products

Rigid syntax has a constructor
J(u,v) with u rigid and v any value,
the K constants of part 1, and
the following names on rigid inputs.

    U_{i,p}(u)       i,p≥0
    C_{p,j}(u)       p≥1, j≥0
    S_p(u)           p≥1

Use the notation A*(a,c) for
evaluation of A with x=a,y=c.
Use ordinary products except at
**syntactic** bottoms x x and y y
on a value σ^p u with p≥1 and
u rigid. At these use S_p(u).
This does not test equality of
arbitrary values.

Use the products of part 1 on
two stacks. As before n₀ · v=σv.
The other products are

    n_{i+1} · σ^p u = σ U_{i,p}(u)
    σ^p u · n_j     = C_{p,j}(u)       p>0
    u · v           = J(u,v)           u rigid
    σ^p u · σ^q v   = J(u,D_p(u,σ^q v))    p>0, u,v rigid.

Here D_p(u,w) starts at w and
applies A*(σ^l u,−) successively
for l=p−1,…,0. In particular
D₀(u,w)=w.

The last product is defined by
induction on p+q. On two nonstacks
all nonleaves give rigid results.
In a layer with l<p the second
input has count q or zero. Products
at unlike leaf bottoms therefore
have smaller sum. Like bottoms
use S or direct J. At every other
application at least one side is
rigid and the other count is at
most max(l,q)<p+q. This proves
the induction and constructs every
product. Thus A* and D_p on **all**
operands are now defined, including
when D starts at a stack. There
is no invocation of a rule during
these calculations.

## 2. Equations

In U start at σ^p u and apply
A*(n_l,−) successively for l=i,…,0.
Call the result T_{i,p}(u). Every
layer is rigid since its second
input is a nonstack. Use

    U_{i,p}(u) → T_{i,p}(u)
    C_{p,j}(u) → J(u,D_p(u,n_j))
    S_p(u)     → J(u,D_p(u,σ^p u)).

Use (1) of part 1 on K(i,j),
evaluating the argument by A* and
the outer product by ordinary
multiplication. Strip its τ(i,j)
prefixes. This gives the rigid
right side for K(i,j).

At fixed sorts, stack labels and
prefix counts these computations
are contexts on the rigid operands.
Thus products respect the congruence
of the equations. All the rules
preserve rigid sort, and the rest
of the sorts and counts are inert.
In particular A* agrees modulo
the rules with ordinary evaluation,
by the S equation.

### Exactness

Represent J by application and K
as in part 1. On word representatives
let U_{i,p}(u) mean H_{i+1}(σ^p u),
C_{p,j}(u) mean (σ^p u) n_j and
S_p(u) mean (σ^p u) (σ^p u).
Then all products represent actual
application up to weak conversion.
For the last product in §1 use
the induction there and p successive
contractions removing the prefixes
of the operator. In the resulting
word u applied to the argument
after p layers, each layer calculation
is justified by the smaller product
checks, with S represented directly.
The same argument now works for
D_p on stacks and with arbitrary
fixed inputs to A*.

This proves the equations for U,C,S
on representatives. For K the product
and (1) of part 1 agree on words up
to the letter contraction. Cancel
their common τ prefixes. Cancellation
is valid by [C121](../research/claims/C121.md)
and weak common reducts, since a
single P prefix cannot contract at
its root. Thus every equation on
values respects conversion on words.

Conversely the equations give

    (σa) · v ≈ a · A*(a,v)

for all values a,v. For two stacks
this is the K rule or the literal
exceptional stack. At a stack a
on a nonstack v use the U equation
on the left, and on the right if
a is positive. Both expand to one
prefix on the same layers. For
a nonstack a use the D calculation,
opening C where the argument is a
stack on either side. In particular
the first layer on the left can
have **any** output sort. The
remaining layers are exactly the
right product. Hence every weak
step of words gives equality of
the evaluated terms with P interpreted
by n₀. Together with C121 and the
representatives, this proves both
implications for βη, even on
divergent inputs.

## 3. Four evaluations

A root level is a stack index or
a prefix count on a rigid term.
Assign the following weights to
the names.

    K(i,j)     max(i−1,j)
    U_{i,p}    max(i,p)
    C_{p,j}    max(p−1,j)
    S_p        p

At a positive operator level p and
right level q the new names in the
ordinary product have weights at
most max(p−1,q). This is immediate
on K,U,C. In D_p on a nonstack
operand all products use two
nonstacks, and the only new names
are S on counts at most max(p−1,q)
by the same induction as in §1.
A rigid operator or 0 needs no
new names. A designated square
costs its assigned count.

Put B₀=h+5 and J₀=2B₀+h+2.
Evaluate A on each of

    (0,n_J), (n_J,0), (0,σ^J z), (σ^J z,0)       J=J₀

with any rigid z. At **every**
product in the syntax tree of A
with positive operator level p
and right level q test

    max(p−1,q) ≤ J.                                       (2)

Use the arithmetic of part 1 for
stacks and the sorts in §1 for
other products. Even on a designated
square the condition is the same
since p=q. Accept when all tests
pass.

Every product other than applying
0 has output level through B₀.
This includes the exceptional stack.
Only 0 can give a higher root level
and it adds one. In particular any
nonleaf giving such a high level
in these tests is a right comb on
the high leaf with all operators
the low leaf, once the level exceeds
B₀+h. All other levels are at most
B₀+h. The sorts and the tests in
the prefix table, including the
exceptional small indices, therefore
take the same branches on all J≥J₀.
A high index has the form J+e with
0≤e≤h, so (2) is decided for every
such J. In particular this test
passes if there are no mixed bottoms
in A, since no first increase on
the high leaf is then possible.
This covers every letter of Comb.

For use in the rules, in **each**
case the output of the whole A
has root level at most B₀+h on
arbitrary assignments. A higher
level would require the entire A
to be a right comb with a single
high leaf at the end and only 0
operators. In One and Two it is
not a right comb. In Comb its
last two leaves coincide.

## 4. Closure and the decision

Suppose (2) passes. Let M be the
maximum of 2J₀ and the weights
of the names in the two evaluated
words. For arbitrary inputs of
root levels at most M the **new**
names in A* have weights through M.
With no 0 assignment no level can
grow beyond max(B₀, the input levels).
With a 0 and a high input use (2)
at that high level. With a 0 and
another input below J₀ the height
bound J₀+h suffices.

Keep all rules on names of weight
at most M. Their right sides use
only these names.

* At S the two nonstack counts are
  at most its weight.
* At C the layers start at count p−1
  on a stack of index j. At U they
  start at level i on a nonstack
  of count p. In both cases subsequent
  operators have lower levels, and
  subsequent operands have levels
  through B₀+h by §3, even if a
  previous layer gave a stack.
* At K the calculation of (1) uses
  the same bound on the body. The
  outside product has left level
  i−1≤M and right level at most
  B₀+h. It therefore also fits.

This is closure on **names**.
The finitely many retained right
sides can contain stack and prefix
labels above M, on which there are
no rules. Equality of the inputs in
the infinite system is exactly their
equality in this finite selection.
In the original oriented presentation
parallel reductions give common
reducts. The single rules on names
have no overlap except in their
parameters, and reducing a parameter
can be repeated in all copies after
opening. No reduction from either
input can leave the retained names.
The converse follows by inclusion.

### Preparing the finite equations

Each U template has a positive
length left path to its rigid
parameter. In a layer on a nonstack
second argument the first product
has that stripped argument on the
left or is C or S on it. All later
products on the spine attach by J.
Inline a C or S on the path if
needed by its direct J rule. In
particular at a root C or S in
a one-slot U this supplies a J.
Following the left path in the
remaining layers reaches the
previous rigid result and eventually
the original parameter. No U needs
to be expanded on this path. Each
edit uses retained rules and preserves
congruence in both directions.

A K right side can be a lone K,
a unary application or J. Collapse
the directed aliases K→K. Concretely
identify each component of these
aliases, since they are equations.
Each such finite component has
either a unique outgoing nonalias
definition or no such definition.
Indeed following aliases terminates
or enters a cycle and the outcome
is shared along each edge. Leave
a component with no definition
free. Expand any unary root in
a remaining ground right side once
by its J rule. These changes again
preserve the original comparison,
by substitution of identified names
in one direction and choice of any
representatives in the other.

The [finite lemma](2026-12-14-sole-uniform-spines.md)
now decides equality. This proves
the [short test](2026-12-14-sole-uniform-brief.md)
on Two, One and Comb. No conclusion
on necessity is intended.
