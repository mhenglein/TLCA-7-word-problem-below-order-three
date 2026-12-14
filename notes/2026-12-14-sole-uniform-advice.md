# One bounded integer for the fixed-letter decision

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-advice-route.md) · ordinary proof

Let P x y=x (y x V₂ … V_d) with d≥3,
and put h=max(1,heights of V₂,…,V_d).
Set

    D = 2(h+2) + 16(h+d+3).

**Result.** There is one partial algorithm
on P,k and two input words. For each P
there is a number n(P)≤D such that

* at k=n(P) the algorithm always halts
  and decides βη equality, including for
  two divergent words,
* at k>n(P) the search does not terminate.

The function n is the number of positive
answers among D uniformly semidecidable
questions on P alone. Thus the bits
needed to specify the integer are at
most ⌈log₂(D+1)⌉. There is no unknown
starting index. In particular the
unbounded onset in the [earlier fixed-letter
proof](2026-12-14-sole-uniform-per-letter.md)
is avoidable. We do not thereby obtain
a decision uniform in P. The promised
integer itself has not been computed.

## 1. Questions about P

Use the following two lists.

1. The 2(h+2) [ground symbolic
   questions](2026-12-14-sole-uniform-ground-prune.md#4-fixed-symbolic-questions).
   Search for finite common reducts
   with witnesses of the specified forms.
2. For each of the 16(h+d+3) types
   and offsets in the [unary proof](2026-12-14-sole-uniform-per-letter.md#1-a-single-count-over-all-ground-restrictions),
   ask if some allowed triple c,b,i
   gives a positive answer. Use the
   same fresh rigid argument and small
   literal J as there. Dovetail over
   triples and proofs.

Count each question once. The triples
in the second list involve the finite
ground restriction through c, independent
of any particular positive stop. The
union of the positive answers in list 2
is attained simultaneously. From any
finite collection of successful triples
increase the coordinate bounds to cover
all of them, then increase the unary
index enough for the common triple.
[Persistence](2026-12-14-sole-uniform-per-letter.md#persistence)
applies at each offset and preserves an
explicit J. We can impose any additional
lower bounds on the triple.

Run the two enumerations until k distinct
questions have been answered positively.
Stop immediately for k=0. At the true
count all positive answers and at least
one witness for each are now available.
Write n_G,n_U for the two subtotals.
In particular n_U is exactly the
additional integer required in the unary
proof. No designated triple or information
about an onset is part of the advice.

## 2. Using the ground answers

Translate both words to values by [the
two-square proof](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself).
Use its positive restriction with a
sufficiently large for these inputs.
Increase s to include the ordinary K
indices from the n_G finite proofs,
as in [ground replacement §4](2026-12-14-sole-uniform-ground-prune.md#4-fixed-symbolic-questions).
Then compute N large enough for all
the tests in that note, larger than s,
and take i=N+δ with δ=h+12. Enlarge
N also for the inputs to be small.
The value of i here is unrelated to
the one used in the unary restriction.

Temporarily write ≈ for comparison in
the positive restriction. The positive
stops preserve the two input comparisons
by [the positive argument](2026-12-14-sole-uniform-both.md#2-the-positive-restriction).
The n_G proofs give small J presentations
in this restriction of all ground marks
that can have one. This is precisely the
necessity and sufficiency of §4 of ground
replacement. The specialized proofs are
finite and effective. For raw steps use
the two matching exposures, and for the
specialized R₀ on a rigid operand use
one U₀ opening.

Distinct ground marks cannot agree.
Comparing F with E would force two long
runs d−1 apart. Comparing two E reduces
to comparing the corresponding F after
d−1 left choices. For F_j and F_l
compare their compulsory second starts
at dj−2 and dl−2 by [the run
test](2026-12-14-sole-uniform-turns.md#3-starts-on-the-ground).
Both lengths tend to infinity and the
offsets differ by at most d(h+2), so
alignment forces j=l. Require N also
to have d(N−1)>d(h+2)+2d, for example.

Keep the positive stops. Additionally
keep E,F equations only through a finite
bound m≥i covering every E,F equation
in the specialized proofs. Leave **all**
other allowed equations active. Write
≡ for this last congruence. We claim that
≈ equality of the two inputs implies
≡ equality.

For completeness apply the
[ground transport proof](2026-12-14-sole-uniform-retain.md#2-retaining-the-comparison)
with the present T_i. Say a pair has
representatives if each is ≡ equal to
a small term. At two ≈ equal rigid
terms with representatives, either the
pair is already ≡ equal or both expose
J with each corresponding pair again
having representatives. Indeed two
marked representatives must be the
same constant. An inert representative
in the positive restriction forces the
same inert constant. Otherwise one has
an unmarked exposure in T_i, and the
other, if marked, has the saved J
presentation. The resulting exposures
transfer to the actual pair by projection
under ≡. In particular the extra free
constants beyond m cause no failure of
exposure in this case.

Induct on the size of an actual common
reduct under ≈ for a pair with such
representatives. At stacks and surviving
constants use the same literal. Strip a
prefix on both sides and on representatives.
At a J reduct use the preceding alternative
and the two smaller child reducts. At
a surviving unary name reach the parameters
by one left choice, or d at U. All unary
equations are active in ≡. At every step
the one-step alternative gives representatives
again or gives ≡ equality, which then
projects for the remaining steps. Thus
the parameters are already ≡ equal or
they have representatives and a smaller
common reduct. Induction and congruence
give the result. This proves the claim
and the converse is by inclusion.

Only finitely many ground rules are
now needed from the inputs. Bound all
K and Q coordinates and stack indices
by the maximum of the input indices,
2h+2 and m+h+1. Every active E,F
opening respects this by its height
bound. Each other active K(p,q) uses
max(p−1,q,h) as an upper bound. A unary
opening respects the bound by the mixed
calculations, including arbitrary
nonstack prefixes. Thus forward reductions
from the inputs stay in the bound.
Consequently the finite ground restriction
with **all** K through this bound and
all unary equations suffices. Restoring
the positive stops and omitted equations
inside this box preserves true proofs
and cannot give a false positive for
full equality. Increasing the box further
has the same property.

## 3. Finishing

Use the unary procedure of the
[fixed-letter decision](2026-12-14-sole-uniform-per-letter.md#2-retention-with-two-unary-symbols-per-index)
with this box as lower bound and n_U
as count. The saved triples can instead
be enlarged as in §1 to include this
box and the inputs. The unary retention
and finite comparison there now apply
unchanged. Translation in both directions
uses [C121](../research/claims/C121.md).
This proves the result.

There is a useful way of stating the
effectivity without an advice input.
At any time use **only** the successes
so far, with their actual proofs, in
the same construction. Use a common
triple for those unary proofs, with any
effective initial choice if there are
none. Keep deterministic choices and
the first proof of each successful
question. The resulting comparison
procedure halts on **every** input
and a yes answer is sound. Indeed all
cuts are then just finite restrictions
of the true equations, and the final
finite comparison is effective even
if the restrictions lose some proofs.
No completeness assertion at a proper
subcount is needed. For example one
can run the construction after each
enumeration stage. This gives uniformly
a sequence of total procedures with at
most D changes of procedure, stabilizing
for all input pairs of this letter at
once. The stage of stabilization is
not given.

The remaining question is whether the
true count, or another sufficient set
of witnesses, can be obtained uniformly
from P. The result does not imply that
every yes answer is needed for a decision.
It also does not cover d=2, other initial
slots or unrestricted bodies. The [general
one-letter question](../research/questions/Q005.md)
remains **open**.
