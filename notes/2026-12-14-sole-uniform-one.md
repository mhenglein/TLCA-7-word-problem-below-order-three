# A single nonleaf argument

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · ordinary argument for review

Consider P x y=x (y V) with V a nonleaf, and neither x x
nor y y anywhere in A=y V. Here d=1. For now exclude

    V = l₁ (l₂ (… (l_r ((u v) w)) …)),      r≥0,

where each l_i,u,v,w is a leaf. In that case the product at
(1,0) gives a cycle of prefixes, requiring a separate
argument. **On all remaining V a uniform decision for full
βη equality of any two closed P-trees follows.** For the
leaf V=x use [C118](../research/claims/C118.md).

Use the notation of [the mixed case](2026-12-14-sole-uniform-mixed.md).
A right comb has only leaves as operators, including the case
of a single leaf. Put H=height(A). The first product of
A(n_i,b) has two nonstacks for nonstack b, since V is a
nonleaf. Mixed products work independently of the stack table.

## 1. Mixed products and the unary argument

On a right stack n_j at j>0 the recursive case computes
A(a,n_j)=n_j · V(a,n_j) with a nonstack. Each nonleaf has
at most one prefix as before. Though the final body here
is prefixed, the last product with a has two nonstacks
and is rigid with the required left child. On two
nonstacks A adds one to stripped left length.

Use the unchanged unary rules. The bound at positive Q
uses the same prefix count, and at Q₀ use the zero-stack
height bound on the whole A. For Z_k(z), k>0, the
innermost layer

    c_k=A(σᵏz,n₀)=σ V(σᵏz,n₀)

is prefixed. The remaining k layers ending at c₀ each
add one to stripped left length and return a J. New
positive Z indices are bounded by max(H,k+R) and Q
indices are as before. In particular the R=0 argument by
[finite comparison](2026-12-14-sole-uniform-finite.md)
applies whenever the constants have been cut to a finite set.

If R>0 the selected occurrence lies in V. Use the notation
s(U) for stripped lengths on source subtrees in §4 of the
mixed argument. The right length at Z_k is k+s(A) with
s(A)=s(V), still strictly increasing. At Q₀ the right
child is prefixed, so it cannot match this rigid right
child. Choose k₀=1+max(3H, the indices of Z in the inputs
and retained active K definitions). Reach stripped c_k by
one right and k left choices. On that path the only prefixed
operand of a layer is c_k itself. It has at most H prefixes,
since A contains the selection and so cannot be y^u x.
The first product may add at most H to the stripped length
of its right argument V, already at most H above the left
length. These gaps are at most 2H. In stripped c_k use
the occurrence induction in the mixed argument with d=1.
Its gaps are at most 3H, strictly less than k₀+s(A), except
at permitted returns with the original parameter as left
child. For an operator with u prefixes use one right and
u left choices to reach the stripped operand, stripping
at the end if needed. The unary descent and termination
proof therefore apply as soon as every retained nonstack
can reach an inert constant.

## 2. V is not a right comb

The numerical test on any two stacks always makes V a
nonstack. Indeed a nonleaf operator cannot return the
zero stack, and hence its application gives a star.
Every positive-left-index product is a nonstack, as the
following table specifies. For i≥2 use n_i · n_j=σ K(i,j)
and the ordinary opening

    K(i,j) → H_{i−1}(A(n_{i−1},n_j)).

The inner body may now have several prefixes, but H_{i−1}
has at least one layer, giving J. At j>0 take

    n₁ · n_j=σ² K(1,j),       K(1,j) → H_j(V(n₀,n_j)).

Indeed n₀ · A(n₀,n_j)=σ(n_j · V(n₀,n_j)), giving exactly
the displayed prefixes and right side. Represent K(1,j)
by h_j(V(P,S_j)), using S_j w ≡ P h_j(w) on words.

For the remaining pair strip the r outer leaf operators
of V, writing the remaining product as B C with B a
nonleaf. At the two zero stacks every right comb of
height t evaluates to n_t. On words its substitution of P
for both variables is literally S_t. The required product
n₁ · n₀ must therefore be congruent to

    σ^{r+2} ( B(n₀,n₀) · C(n₀,n₀) ).

Define it by the following cases, with D=K(1,0) only
where needed.

* Both B,C are right combs of heights p,q. Then p≥1 and
  (p,q)≠(1,0) by the exclusion. Use σ^{r+2}(n_p · n_q)
  from the already specified table directly. There is no D.
* B is not a right comb. Use σ^{r+2}D and open D to
  B(n₀,n₀) · C(n₀,n₀). This is rigid since the operator
  is nonstack. If its root is unary, open it once to J.
  Represent D by B(P,P) C(P,P).
* B is a right comb of height p≥1, and C is not a right
  comb. Use σ^{r+3}D and open D to H_p(C(n₀,n₀)). This is
  a J by the nonstack operand. Represent D by h_p(C(P,P)).

These tests define the products before any opening,
including when D occurs in its own opening. None requires
a representative defined from itself. The product at
(1,0) on words satisfies the displayed formula by a root
step, and each choice of representative realizes the
corresponding prefix count. All other K with i≥2 have
the original representative h_i(S_j). Products on
representatives thus give application. For each rule,
including D, compare on words after applying the known
number of prefixes and cancel them by [C121](../research/claims/C121.md).
In the other direction the same table checks the product
equation modulo the rules. Hence the value test remains
exact in both directions.

### Changes to the constant bounds

The X and Y records of the whole A still describe the
openings outside the small exceptions. Compute the
maxima and shift the raw records first. Only if a resulting
pair is actually (1,0) and D is omitted, replace it by the
single literal K(p,q) in the first case above. In an
ordinary opening this can happen only at size parameter
max(i−1,j)≤1 because every recorded positive coordinate
is at least that parameter. All these small rules and
D itself have b≤2H+2. Indeed the two heights p,q are
at most H, and mixed products do not increase this
bound. For two positive assignments both possible
successors are still given by the bottom pairs.

For R=0 the finite cuts in §3 of the mixed argument
are unchanged, using the height bound for small rules.
In the y x only case any new positive pair at a small
rule is covered by the absolute difference allowance.
In the x y only case the small rules can add bounded
positive weights, still below k. In the case of both
orientations no small rule approaches the first threshold.

For R>0 a selected occurrence in V contributes F_{i+R}
at F_i for i>1, unchanged even at i=2 since that record
is not (1,0). To reach an inert constant from any
retained K choose y x at a positive pair, including E_j.
This decreases the sum up to F_j, except that at E₁
the transition may replace the missing D by K(p,q).
In the latter case V at the two zeros has just that
one record. The selection forces (p,q)=(1+R,0). Thus
one is already at an F admitting the stated jumps.
If D exists instead, its opening retains the selection
F_{1+R} from the two zeros by the support calculation.
This proves the required accessibility.

Use the [hidden-index argument](2026-12-14-sole-uniform-hidden.md)
in the tie case with the following changes.

* A block has length one. Its first product is still a
  J and contains the stripped V. The μ test, delay test
  and B_m closure need only that product, the mixed
  bounds and both orientations. In particular the
  two-nonstack induction on prefix counts still has
  strictly smaller total counts in every call.
* In §5 use N+H+5 for the prefix bound when enumerating
  two-hole products, since the table at (1,0) can
  directly supply up to H+4 prefixes. A D definition
  is either the product on B,C with at most one unary
  expansion or an H layer sequence on C. Both respect
  the section count.
* The first two run sizes at positive assignments are
  a,b with gap zero. Indeed A(n_a,n_b)=σH_b(V(n_a,n_b)),
  and H_a has a changed final block. At E_j there is
  just H_j on V, giving the same large second run.
  The one-step and height bounds in §§6–7 still hold.
  The lower cost of a record increase uses H_{i−1} or
  the first coordinate after a high E, both unchanged.
  The only changed small size bound is 2H+2. In the
  proof of (3) the target t=⌊P/2⌋ exceeds that fixed
  bound, so the large size threshold is unaffected.
* Thus the first literal, phase and positive cut proofs
  apply, with small exceptional records bounded by 2H+2.
  The final F cut uses the jumps already proved.

This gives the decision in the noncomb case under the
single exclusion.

## 3. V is a right comb

Here is a separate decision by finite ground equations. The
whole body x (y V) is now a right comb with k=H+1 operators.
Write its final two leaves as α β with α≠β. Let u≥1 count
the final consecutive α operators before β, and let v≥0
count the β operators between the last two α operators.
Both α operators exist since the first two operators are
x,y and V is a nonleaf.

Compute the mixed products without unary names. In particular
use (σa) · n_j = a · A(a,n_j) for nonstack a, even at j=0.
First settle two nonstacks by total prefix count. For each
j compute the left-stack order on a nonstack b first. At
zero add a prefix. Otherwise in A(n_{j−1},b) all nonleaves
are nonstacks by the preceding stage, and the outer product
on two nonstacks is rigid. This gives n_j · b = σ H_j(b).
Then induct on operator prefix count at a right stack n_j.
In A(a,n_j) the only possible right-stack call with a
nonstack operator is the bottom x y, whose operator a has
lower prefix count. Every other nonleaf uses a left stack
on a nonstack or two nonstacks. The result is a nonstack,
possibly prefixed, so a · A(a,n_j) is a J. This proves
totality. Touched nonstack inputs retain all their literal
constants. All products still respect application on words
by the prefix rule and the identity for S_j w.

### Stack table

Set n₁ · n₀=n_k since a root step gives exactly S_k.
The left-zero clause is unchanged. At any remaining pair
U=(i,j), i>0, we will give a nonstack N(U). Evaluate the
body from the inside on stacks with x=i−1, y=j, stopping
at the first pair that needs such a nonstack. Call it
D(U). If α,β receive respectively s,t the table is

| assignment | D(U) |
|---|---|
| s,t>0 | (s,t) |
| s=0<t | (t,t+u) |
| s≥2, t=0 | (s,0) |
| s=1, t=0 | (1,k+v) |

Indeed a zero operator adds one. In the last row the bottom
gives n_k, then v zero operators add v, then a further α
is applied. This proves the table and shows every D(U)
is another remaining pair. The outer operators left to
apply after this step are a known list O_U of stacks.

Call U active if O_U contains a positive index. The first
and third rows are active by the two occurrences of α.
After the second row the next pair is in the first row
unless t=1. At t=1 the next pair is (1,1+u), so either
the third row applies or the second row at t=1+u≥2.
The fourth row also leads to the pair (1,k+v) of these
types. Thus every chain encounters active pairs with an
effective finite delay.

At active U let q be the number of outer zeros before the
first positive index p, reading O_U outside in. Define

    N(U) = σ^{q+1} K_U.

At an inactive pair define N(U)=σ^{|O_U|}N(D(U)).
This recursion terminates. For each active U compute
O_U applied to N(D(U)) using the mixed products. The
operator n_p supplies one prefix on a J by H_p, since
the operand is a nonstack. The outer zeros supply q
further prefixes. Open K_U to the J under those prefixes.
Only the next active K on the D chain occurs in that
opening, at least once. Denote the corresponding pair by
f(U).

For the word representative of K_U take h_p(w), where
w is the actual operand word under S_p after the inner
numerical steps, leaving the product at D(U) as a word
of two stacks. Thus S_i S_j represents the prescribed
N(U) up to conversion, directly at an active pair and
then by the finite recursion at an inactive pair.
This is independent of the K rules. On evaluating the
body using N the prescribed value is obtained modulo
the ground equations. Conversely cancel the q+1 common
prefixes on representatives to justify the K rule by
[C121](../research/claims/C121.md). This gives exactness.
The parallel and deletion proofs now just concern ground
rules opening K to J.

### Trajectories

For α=y, whenever i≥2,j>0 the next pair is (j,i−1),
decreasing the sum. At E_j=(1,j) with j≥2 the next
pair is F_j=(j,0), and E₁ goes to E_{k+v}. At F_i
for i≥2 the next pair (i−1,i−1+u) leads by repeated
swaps to E_{u+1}. Indeed two swaps subtract one
from each coordinate until the first reaches one.
Thus the forward closure from the finitely many input
literals under f is finite and computable by enumeration.

For α=x a pair with i≥2,j>0 goes to (i−1,j).
F_i with i≥3 goes to F_{i−1}, and F₂ goes to E_{k+v}.
Each E_j goes to (j,j+u), and then to E_{j+u}.
Consequently every f chain reaches an active pair

    z_j=(2,j),      j≥2,

and its succeeding visits to this set have subscripts
j+u,j+2u,… . Choose N larger than the first such j
on each chain from the inputs. Retain the finite
trajectories until and including their first z_j
with N≤j<N+u. Stop at these last pairs. With no input
literal no K rules are needed.

To justify each stop, take its marker K_{z_j} and suppose
it equals another value on the retained alphabet. Omit
the rule of a sufficiently late z_{j+tu} unused in this
finite proof, outside the retained alphabet. Distance by
projection and prefix removal to that inert literal is
finite at the stop and preserved under equality. From
any retained value every route to the late literal must
enter the stop first. Successive literals follow the
deterministic f chain. After the retained part the
different stop subscripts give disjoint progressions,
and a meeting between those progressions would force
the same subsequent visits to z. Thus a different
representative would have strictly greater distance.
This proves separation and permits deletion.

In both cases keep only these finitely many active rules.
The resulting reached set is closed under projection.
Use finite ground congruence closure on subterms of the
inputs and equations, treating the remaining constructors
as free functions of the specified sorts. For completeness,
if the roots are still distinct after closing, use the
computed classes as values and give each sort a default
additional element. A function on classes returns the
recorded result class if present and otherwise its sort's
default. Closure makes this well-defined. This model
satisfies the retained equations and separates the two
inputs. Thus both answers are effective.

This finishes the decision with the stated exclusion.
[Q005](../research/questions/Q005.md) remains open.
