# Treating the whole argument as one tree

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · ordinary argument for review

Consider

    P x y = x A,     A = y V₁ … V_d,     d≥2.

Require that A contain no x x or y y as a subtree. Write H for
its height, leaves of height zero. In particular V₁ is x or a
nonleaf. The first case already has a
[uniform decision](2026-12-14-sole-uniform-local.md) including
[two positions](2026-12-14-sole-uniform-short.md). No first
argument is prescribed here.

Here is a uniform decision on all pairs of closed P-trees,
including divergent ones, **provided at least one of the
following holds**.

* V₁=x, or only one of x y and y x occurs.
* There is no subtree (y^u x) y with u≥2 in A.
* The two positive increases in §3 do not tie.

The extra work concerns a nonleaf V₁. The product, support
and unary arguments below work even at a tie. §3 uses
[the two orders](2026-12-14-sole-column-order.md) only where
they give the required separation. The bounds are computed
from the **whole** A. This counts applications crossing the
first two positions.

## 1. Products and the exception

Assume V₁ nonleaf. Use the [value system](2026-12-14-sole-uniform.md#1-ingredients)
with this A. Write S_i=P^i P. On words put h₀(v)=v and
h_{i+1}(v)=h_i(A(S_i,v)). Thus S_i v is convertible to P h_i(v).
On values write H₀(v)=v and H_{i+1}(v)=H_i(A(n_i,v)).
The subscripted H_i is an operation, distinct from the height H.

There is one possible exception. Test if d=2 and V₁(n₀,n₀)
is a stack n_t. This calculation uses the stack-only test
below and t≥1. Just then use

    D=K(1,0),       n₁ · n₀ = σ²D.

The ordinary product n_i · n_j for i>0 gives σ K(i,j)
elsewhere. All other clauses, including unary definitions,
are unchanged.

Here are the product checks. The two-nonstack induction on
total prefixes works since all bottom pairs are mixed. The
result is a J with stripped operator on the left, preserving
both supports and introducing no names. Induct on j for the
two orders with n_j. First n₀ · b adds one prefix. At j>0
compute A(n_{j−1},b) for nonstack b. Every nonleaf is a
nonstack by the previous stage, and V₁ is a nonleaf. The
first product thus has two nonstack inputs and is rigid.
Hence n_j · b = σ H_j(b), with H_j(b) rigid, even for
prefixed b. In the other order the recursive case computes
A(a,n_j) on the nonstack a obtained by stripping one prefix,
with j>0. Every nonleaf is a nonstack with at most one
prefix. Use the just proved first order, two nonstacks,
direct right-stack clauses and induction on the original
operator prefix count when calling a · n_j. The second
spine product is rigid. This gives totality, rigidity at a
right stack, preservation of the nonstack support and the
usual mixed bound on b of [§2](2026-12-14-sole-uniform.md#2-what-was-the-last-constant-opened).
No such product uses the exceptional clause.

Open ordinary K(i,j) to H_{i−1}(A(n_{i−1},n_j)). In the
exceptional case open D instead to

    H_t(A(n_t,V₂(n₀,n₀))).

All right sides are rigid. At j>0 the first spine product
is a prefixed nonstack, so the second is rigid. At j=0 a
nonstack first argument gives a prefixed nonstack again.
A stack first argument n_v has v>0 and gives n_{v+1}, then
a single prefix on a rigid value. The third product if
present is rigid. With just two positions, i>1 supplies a
nonempty H_{i−1}. At i=1 we are precisely at the exception.
Its H_t is nonempty. A(n_t,V₂(n₀,n₀)) is a nonstack, even
when V₂ gives n₀, by the same analysis with t>0. Whenever
a K right side is unary at the root, open that unary symbol
once to J. Each unary opening still has its parameter on
the left. For Z_k this uses two nonstacks at the final
product since A(σᵏr,n₀) is rigid. Expanding a root once
preserves congruence in both directions.

To check the equation at the exception put v=V₂(n₀,n₀).
We need n₀ · A(n₀,n₀) = σ(n_{t+1} · v) modulo the rules
to give σ²D. For v nonstack use the H identity, and for
v=n_s use the ordinary K(t+1,s) definition. Both yield
the displayed opening after two prefixes, modulo unary
expansion. Elsewhere the ordinary equations give
(σa) · b ≈ a · A(a,b) as in the [length paper](../paper/length.tex).
Represent D by h_{t+1}(V₂(P,P)), since

    (P P) P → P (S_{t+1} V₂(P,P)) ≡ P (P h_{t+1}(V₂(P,P))).

Here V₁(P,P) is literally S_t because only a right comb
of leaves evaluates to a stack on two zero stacks. The
other representatives are unchanged. Thus products on
representatives give application. The D rule respects the
representatives by its formula, and for the remaining K
rules use cancellation after applying P. This proves both
directions for full βη conversion using [C121](../research/claims/C121.md).
The argument by common reducts, projections and rule deletion
is unchanged.

## 2. Records

On A use (x,y)=(0,1) for X and (1,0) for Y. Evaluate
numbers and stars. A star propagates, retaining all records
from both children. A pair (0,q) returns q+1. A pair (p,q)
with p positive records itself and returns a star. This
test works at any numerical assignment, since the double
prefix has the same literal support as one prefix.

In ordinary K(i,j) the literal constants are exactly the
records in A at (i−1,j). Indeed a mixed product retains
the nonstack support, H layers on a nonstack retain it
too, and no unary expansion adds a constant. For i≥2 and
j>0 these are K(i−1,j) if x y occurs and K(j,i−1) if
y x occurs. At E_j=K(1,j) add j−1 to every positive
coordinate of X. At F_i=K(i,0), i>1, add i−2 to every
positive coordinate of Y. The shifts follow by induction,
since any nonleaf with a numerical result is a chain of
zero operators ending at the positive leaf. Every ordinary
opening has b≤max(i−1,j)+H. At the exceptional D the height
bound on V₂ at zero is H, t≤H and A contributes at most H
more, giving b≤2H+1. Neither a mixed H layer nor a unary
expansion enlarges these bounds.

Let R be the largest of zero and all u−1 for subtrees
(y^u x) y in A. At F_i, i>1, exactly these subtrees for
u≥0 can supply F_{i+u−1}, in the sense that every zero-column
record arises this way. Thus no F index exceeds i+R.
If R>0 there is a literal F_{i+R} for each such i. In an ordinary
F₁ opening at R>0 the selected occurrence gives σ F_{1+R}. Enclosing
products preserve the literal even if they strip the prefix.
In the exceptional D rule a selected occurrence cannot be
in V₁, which is numerical at zero. In V₂ the literal survives
as before. The remaining case has V₁=y^u x and V₂=y, with
t=u=R. The D opening then contains F_{1+2u} from A(n_u,n₀).
This longer first jump is bounded by 2H+1.

## 3. A finite cut of the constants

For clarity, a stage with set S and assigned K=z uses the
following argument from [C143](../research/claims/C143.md).
Sets of values increase by inclusion. Earlier and unassigned
roots in S, other than inert constants, preserve S by each
projection. Take a path from z through unassigned roots to
a later assigned constant absent from S, with the whole path
in the next set. First impose a temporary ceiling on assigned
rules. Descend from above it, where assigned rules are inert.
No preterminal term matches a later assigned root, and the
endpoint matches nothing in S, by separation already proved
at later stages. A hypothetical different representative of z
in S can therefore be projected along the path, using it
again at each return to z. This gives the impossible endpoint
match. This argument needs no numerical bound on the ceiling,
since a proof is finite. At the chosen initial stage drop
all rules assigned there and later. This is valid by the
[deletion principle](2026-12-14-sole-uniform.md#1-ingredients)
and nesting. On these paths one reaches a literal K in an
opening by stripping prefixes and selecting a child or a
unary parameter containing it.

In all choices take k≥100(m+H+1), where m is the maximum
b on the inputs. In particular a threshold differing from
k by at most 10H+10 exceeds both m and 2H+1. Bounds below
restrict literal K only. A positive K means j>0.

**Only y x occurs.** The X records give just F_j at E_j.
The positive transitions K(i,j) to K(j,i−1) preserve
|2(i−j)−1| while positive, and the sum drops. Positive
pairs from F openings have both coordinates within H of
i−1 at F_i, i>1. At F₁ use §2. Allow positive pairs of
absolute quantity at most 4(m+2H+2)+1. This is closed before
the F cut and bounds all E indices by 2(m+2H+2)+1. Allow F
indices through k+R−1. When R>0 assign F_k at every stage k.
The path to F_{k+R} satisfies the stage argument by §2.
When R=0 no rule crosses the F bound. After this restriction
positive sizes through k+R+2H+2 suffice by §2 and the sum
drop with nonincreasing maximum.

**Only x y occurs.** Now R=0, and F_i, i>1, supplies only
F_{i−1}. Give a positive K(i,j) weight j. Put
L=max({0}∪{q−1 : (p,q) in X, q>0}). Allow weights through
k+L−1 and all F. If L>0 assign E_k at each k. Follow a
positive literal with second coordinate k+L, then lower the
first coordinate to reach E_{k+L}. The path is in the next
set, all its intermediate positive roots have first index
at least two, and earlier rules preserve the current set.
If L=0 weights already stay bounded. Now all coordinates
through k+L+2H+2 suffice by the input, X and F₁ bounds.

**Both occur.** Give positive K(i,j) weight w=max(i−1,j).
Use max ∅=−∞. Compute

    C = max {p−1 : (p,0) in X},
    A₊ = max {w(p,q)−1 : (p,q) in X, q>0},
    G = max {w(p,q)−2 : (p,q) in Y, q>0},
    L = max(0,A₊,C+G−R).

C is nonnegative by y x. By §2 the F indices and positive
weights at E_j are bounded respectively by j+C and j+A₊,
and at F_i, i>1, by i+R and i+G. All finite bounds are
attained except possibly i+R at R=0. The weight cannot
increase at any other positive rule. A positive literal
of weight W can reach E_W without an intervening E or F.
If j<W take K(j,W) first, then keep selecting x y to
lower the first coordinate.

Write s=k+R−C. Let T_k bound F indices by k+R−1 and
positive weights by s+L−1. Let U_k raise the F bound
alone by one. Then T_k ⊆ U_k ⊆ T_{k+1}. Every F_i with
i<k and E_j with j<s preserves T_k. The remaining cases
are as follows.

* At R=0 and L=0 all rules preserve T_k.
* At R=0 and L>0 assign just E_s to T_k. When A₊=L
  select a positive literal of weight s+L, then E_{s+L}.
  Otherwise go via F_k and its positive literal of weight
  k+G=s+L, then to E_{s+L}. F_k is unassigned in this case
  and the whole path is in T_{k+1}. In particular the tie
  at R=0 needs no extra condition.
* At R>0 and L=0 assign just F_k to T_k. Use F_{k+R}
  as endpoint in T_{k+1}. All E in T_k have index <s.
* At R>0 and L=A₊>C+G−R with L positive, assign F_k
  to T_k and E_s to U_k. The F opening reaches F_{k+R}
  inside U_k since k+G<s+L. The E opening reaches a
  positive of weight s+L, and then E_{s+L}, all inside
  T_{k+1}.
* At R>0 and L=C+G−R>A₊ with L positive reverse the
  assignments. From E_s go to F_{s+C}=F_{k+R} inside U_k
  since s+A₊<s+L. From F_k go via weight k+G=s+L to
  E_{s+L} inside T_{k+1}.

In each two-stage case the first assigned rule preserves
U_k, so the previous argument applies in the displayed order,
with the proof running backwards. The only omitted case is

    R>0,     A₊=C+G−R>0.

Without the omission the first rule might need both bounds
raised. For V₁=x the earlier independent positive cut already
bypasses this obstruction.

## 4. Unary indices and decision

For R=0 no unary rule introduces a positive Z index above
the greater of H and the current positive index, or a higher
Q index. For R>0 every retained nonstack can reach an inert
constant. Descend to a literal. Unless already stopped,
from a positive pair follow the y x occurrence, always
present for R>0. It gives K(j,i−1) and decreases the sum.
At an F take the selected jumps of §2. The first exceptional
jump is below k, and later jumps cannot skip all indices
k,…,k+R−1. Use distance to the inert constants in this
system, with all unary rules, as in §5 of
[the length paper](../paper/length.tex).

Here are the bounds for both cases. In a Q rule on a rigid z
the body A(z,n_j) gives Q indices at most j and positive
Z indices at most H. As in Lemma 7, n_t · b on a nonstack b
with at most one prefix creates only Q below t and positive
Z indices at most H. Induct on t. At t=0 add a prefix. In
A(n_{t−1},b) when t>1 all nonstacks have at most one prefix
by the induction and direct right-stack clauses. For t=1
a left zero stack can give a chain of up to H+1 prefixes,
and right zero calls give indices at most H. The body ends
rigid in either case. This proves the mixed estimate. Apply
it on A(z,n_j) for j>0, and use the zero-chain bound at j=0.

For Z_k(z) the exposed right child has innermost layer
c_k=A(σᵏz,n₀) and then c_i=A(σⁱz,c_{i+1}) for i=k−1,…,0.
All new names occur in c_k. Positive prefixes there come
only from a left y or x itself. The count is at most H
except for y^u x, where it is k+u. Applying this to y
creates at most index k+R. Every other new index is ≤H,
and the only new Q can be Q₀. This proves the stated
closure at R=0, so use the
[finite comparison](2026-12-14-sole-uniform-finite.md#2-descriptions-and-their-finite-operations)
in that case.

For R>0 let ℓ count left choices to the rigid hole after
stripping prefixes. For nonstack values of source subtrees of A in c_k
compute this length by

    s(x)=0,    s(y U)=s(U),    s(U V)=1+s(U) for U≠y.

At a right y, a rigid operator gives J with that operator
on the left. A prefixed operator gives a unary name with
stripped operator as parameter. Both add one. The first product of the spine
is σV₁(σᵏz,n₀), the second rigid. Thus s(A)=s(V₁)+d−1.
Each preceding layer adds d, giving right length
λ(k)=dk+s(A), also valid at Q₀ with k=0. It is strictly
increasing. By the offset lemma of the paper a match to
Z_k requires a rigid right child with right length minus
left length λ(k) for contexts on the same parameter.
Choose k₀=1+max(2H, all Z indices in the inputs and
retained active K definitions). Then λ(k₀)>(d+2)H.
In both cases allow Q through the maximum of zero and
the Q indices on these same inputs and K definitions.
At R=0 use the analogous Z maximum raised to at least H.
At R>0 allow Z through k₀+R−1 and mark k₀,…,k₀+R−1.

For k≥k₀ reach the chosen copy Z_{k+R}(z) by taking right
and dk left choices, then using Appendix B on **the whole
A**. Each earlier layer starts with rigid c_{i+1}. The
right lengths are at most ℓ(c_{i+1})+H by the two-nonstack
height bound, and every left length is at least ℓ(c_{i+1}).
Inside c_k follow the chosen occurrence (y^{R+1} x) y.
The following gives the intermediate tests explicitly.

* Strip prefixes and pass through a left y. At a right y
  with the selection inside the operator take the left
  projection. This is a J with a stack on the right or a
  unary symbol of index ≤H since a subtree containing the
  selection cannot be y^u x.
* For two nonstacks σ^u W and v, the product is J(W,v₀).
  Here v_u=v and v_i=A(σⁱW,v_{i+1}) down to zero. Each
  layer adds d to stripped length even when v is prefixed.
  If W differs from z, u≤H and the right length is at
  most (d+1)H. If W=z a match permits return to the
  initial class by left projection. Enter the operator by
  going left. For a selected operand go right and du left,
  stripping v at u=0.
* On the latter route let b be the operand of a layer,
  a its stripped length and p its prefix count. All
  argument lengths are at most H+max(a,ℓ(W)), and the
  exposed left lengths are at least a. Only the first
  product may add dp to the right length, by applying
  the same two-nonstack product formula to b and the
  computed V₁. Only b=v can have p>0. Then p≤H since
  v contains the selection. Thus the gaps are at most
  (d+2)H. No match to Z_k is possible here.

This includes a rise inside V₁ and the second product
itself when V₁=y^u x, V₂=y. The path has no constant root,
no other high positive Z before its endpoint and only the
permitted returns. Apply the finite-proof descent of
Appendix C with rise R, then the weighted comparison of §7
as in [the two-copy proof](2026-12-14-sole-uniform.md#5-the-other-two-finite-bounds).
No choice of proof ceiling is needed. This proves the
stated decision subject to the indicated earlier lemmas.
The unrestricted [single-letter problem](../research/questions/Q005.md)
is open.
