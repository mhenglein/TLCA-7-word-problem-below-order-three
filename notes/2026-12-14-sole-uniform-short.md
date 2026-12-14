# Two positions after y

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · ordinary proof for review

The [local cut](2026-12-14-sole-uniform-local.md) also works for

    P x y = x (y x V),

where V is a nonleaf tree on x,y with no x x or y y. Together
with [C119](../research/claims/C119.md) for the one-argument
case and V=x, and [C122](../research/claims/C122.md) for V=y,
this gives a uniform decision on the same syntax for **every**
list length d≥1 beginning with x. The older leaf cases have a
different prefix equation. We do not assume they have a finite
prefix count.

## 1. A different value at one stack pair

Write A(x,y)=y x V(x,y) and use d=2, h=height(V). Retain all
products of the [two-copy construction](2026-12-14-sole-uniform.md)
except that n₁ · n₀ = σ²D, with D=K(1,0) a rigid constant.
The mixed and two-nonstack computations are identical in
form to those of the local cut. In particular they introduce
no stack-stack multiplication and use no special case for D.
Retain the Q,Z rules.

For i>0 put

    H₀(v)=v,      H_{i}(v)=H_{i−1}(A(n_{i−1},v)).

This time allow an initial *nonstack*, including a prefixed
one. The first layer is rigid because the first product
applies a nonstack to a stack. As before n_i · v = σ H_i(v)
for nonstack v. Open all K(i,j) except D by the usual rule
H_{i−1}(A(n_{i−1},n_j)). Open D instead to

    A(n₀,V(n₀,n₀)).

Here and below the products evaluating V already use the
double-prefix clause. At j>0 the inner body starts at a
prefixed nonstack and ends rigid. At j=0, i>1, it starts
at n_i and ends at σw with w rigid. The nonempty H_{i−1}
makes it rigid. For D, V(n₀,n₀) is either a stack n_t with
t>0 or a nonstack, so the displayed opening is also rigid.
If any K right side is rooted at a unary name, expand that
one name once to J. This preserves the generated congruence
and the support and does not increase b.

For the exceptional product equation the value of
n₀ · A(n₀,n₀) is σ(n₁ · V(n₀,n₀)). If V evaluates to n_t,
then t>0 and K(1,t) opens to A(n₀,n_t) up to the possible
unary expansion. If it is a nonstack use the H₁ identity.
In either case the answer is congruent to σ²D. At every
other pair with i>0 the expected n_{i−1} · A(n_{i−1},n_j)
is σ times the K opening by the same H identity. Thus weak
contractions preserve congruence. In the reverse direction
keep all the other word representatives and give D the word
A(P,V(P,P)). Indeed

    (P P) P → P ((P P) V(P,P)) → P (P A(P,V(P,P))).

Consequently the products on representatives still give
application. This check uses no K equations. For D the
opening now respects representatives directly. For all other
K use the usual one-prefix cancellation. [C121](../research/claims/C121.md)
still applies. Hence value congruence is exact and the
parallel proof and deletion principle apply to the J-rooted
openings.

## 2. Local parsing

For a positive pair the successor on the left is K(j,i−1),
at offset 2i−1. In the special first product n₁ · n₀ at
E₁ the operator has two prefixes, but the second product
still puts D on the left with a nonstack on the right after
exposure. The complete blocks are W_t=(*,t), and each
positive short part consists of one star.

At F_i, i>1, let v=V(n_{i−1},n₀). The second product
is σw with w=K(i,t) for a numerical n_t, and otherwise
w=H_{i−1}(A(n_{i−1},v)). A numerical t is positive since
V is a nonleaf. The F_i trace now starts with

    W₀ … W_{i−3}, (*,*), then a run of index i at 2i−2.

Indeed the innermost H layer acts on σw. It replaces the
last entry of W_{i−2} with a star. Its last left choice
enters w, which starts with the stated run in both cases.

In the proof of local extraction replace M by
4+max(2h+2, input heights) and T by 2h+10. The ordinary
inner bodies have height at most h+2. The D opening before
any root compilation has source height at most 2h+2, with
leaves n₀. Thus the same bound on the number of safe pieces
applies. All safety arguments for mixed products work with
d=2 and the possibly prefixed input to H. The D opening has
b≤2h+2 by the tree height estimate, so it cannot supply the
first large literal. At all other small literals b is at
most T+h+1 as before.

The forbidden intervals and alignment of runs in the initial
positive segment of the [local proof](2026-12-14-sole-uniform-local.md#3-local-extraction)
are unchanged. The parse of an opposing literal K(e,f) with
e≥T needs two modifications.

* If f=0 the first run has index e−1. It aligns at a group
  of first index i≥e−1. At offset 2e−2 the next run of index
  e starts strictly inside this group for i≥e, or one place
  into its successor for i=e−1. Neither is possible.
* If f=1 the first run of index e aligns at i≥e. The next
  constant is E_{e−1}, then F_{e−1}. Its initial run of
  index e−2 starts at 2e, strictly inside the current group
  for i>e or one place into its successor for i=e. The
  alignment argument applies also at e−2 since T=2h+10.

For f>1 use the same one-based entry 2e, then 2 min(f,j).
For a small e but large f, shift to K(f,e−1) as before.
Thus the extraction, the reversed use of extraction and the
support contradiction go through. D may supply an unbalanced
small pair, but not either of the large literals in this
argument. At D each positive literal has size ≤2h+2, so
in the case without x y use the starting absolute difference
bound 2(m+2h+2)+1. The chosen s−a still exceeds this.
The same bound on D suffices for the allowed region.

## 3. Completing the decision

The F column proof uses the same maximal rise R. For R>0 the
selected (y^{R+1} x) y in V gives σ F_{i+R} at every F_i,
including i=1 at the two zero stacks. Enclosing products
preserve the literal F_{i+R}, though they may remove its
prefix. In particular V(n₀,n₀) is then a nonstack and
A(n₀,−) preserves its support in the D rule. Thus direct
jumps from every F remain available when R>0. For a zero-column record at i>1
the same bound i+R applies. At D the fixed bound 2h+2
suffices with k=s+2h+10. No new case enters a unary rule.

For R=0 apply the [finite automaton proof](2026-12-14-sole-uniform-finite.md)
unchanged. For R>0 use §5 of the local argument, with the
selected copy always in position two. The innermost layer
has left length one, as required for d=2. The route reaches
the second product by one right and 2k left choices for a
unary Z_k. This product has left child z and permits a return.
One right and 2(k+1) left choices reach the stripped argument.
The proof of the layer bounds needs only the first product
and the remaining arguments, here one. The unary descent and
weighted comparison finish as there.

The statement concerns a single prescribed outer form.
[Q005](../research/questions/Q005.md) remains open.
