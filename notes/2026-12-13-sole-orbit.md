# Comparing one recursive letter with an arbitrary unary update

13 December 2026 · [A126](../research/approaches/A126.md) · ordinary proof

**Theorem.** Let A range over all nonempty application trees with one placeholder. Fix the binary letter

    P x y = (x x) A(y).

There is a single decision procedure given A and two arbitrary closed application trees over P, for full βη equality. Allow different inputs and arbitrary nesting. For a non-leaf A, equality on these trees coincides with weak convertibility. This is a family within the single-letter question. The letter on both sides must be the same.

If A is a leaf then P η-contracts to the unary duplicator. Use [the unary result](../research/claims/C001.md) for βη. In particular there is no reason to identify weak equality with this conversion in the leaf case. A weak step replaces P u v by (u u) A(v) in an application context, and weak convertibility is the equivalence it generates. Henceforth A has a fork. Write “equal” for βη equality and S(u) = P u, D(u) = u u, R = P P. The key calculation is

    R u → R A(u).

The two sides of a comparison can take different numbers of these steps. The main point is to bound that difference even inside a growing tree.

## 1. A rank that ignores the changing state

Use the [four comparison rules](../research/claims/C019.md) on open words. Use reflexivity on P and on variables at height zero, with reflexivity on applications built by splitting. Adding the P axiom preserves the criterion. Give each other rule height one plus the largest premise height. A proof in this note means a finite comparison by those rules. Every proof starting with words over P uses only P and variables. Define a rank r by

    r(P) = r(variable) = 0,
    r(s t) = 1 + (if r(s) = 0 then r(t) else r(s)).

Each proof preserves rank. A redex P u v and its contractum D(u) A(v) both have rank r(u)+2. The same holds in contexts. Applying any term to a fresh variable adds one, and splitting uses the displayed formula. These facts cover all rules, including η tests. This invariant works even if the last argument of the contractum is an arbitrary tree on u,v.

A closed word is bare P, a partial S(a), or saturated, written H for this last class. The last class has at least two arguments on the left spine and rank at least two. On words with variables over this alphabet, the result of any head step belongs to H. A root step has result (u u) A(v), and an extra argument preserves saturation. A term in H is never ready for a fresh test, since a test needs a bare atom or a bare atom with one argument on at least one side. Thus two saturated words must reach a split after finitely many initial steps in any finite proof. We need three consequences.

**Splitting.** If h,k are saturated and h u equals k v, then h equals k and u equals v. Both conclusions have strictly shorter proofs. Follow the initial head steps up to the first split. Neither side can take a fresh test. All the steps are on h,k alone. Restore those steps on the left child comparison, and use the right child comparison unchanged. At least the split itself is saved. Symmetry exchanges the sides without changing proof height.

**Different classes.** Bare is separated by rank. A closed partial cannot equal a saturated word, even an open one. Otherwise take a shortest proof of S(a) equal to h saturated. Rank forces a non-bare. A split would compare P with an application, impossible by rank. The only remaining rule tests both words on a fresh z. Compare S(a) z with h z. Neither admits a further test before a split. If the left side has not stepped by that split, its left premise is a shorter forbidden comparison with a saturated right end. If it has stepped, D(a) is saturated, and the final argument A(z) compares with z, impossible by rank. We use names, so extending the set of variables leaves a closed word unchanged.

**Diagonal cancellation.** A proof comparing D(a) with D(c) for closed words gives a proof comparing a with c of at most the original height. Induct on that height. Rank gives r(a) = r(c). At zero rank both are P. If both are saturated use splitting. If a = S(u), c = S(v), the rank-one case has u = v = P, so their partials agree by a single split, within the available height. Otherwise u,v are non-bare. The two first head steps, if taken, give

    D(u) A(a),    D(v) A(c).

Both prefixes are saturated. At the first split, if neither side has stepped the left premise suffices. Just one stepped side would compare a partial to a saturated word. With both steps taken, restore all subsequent head steps on the left premise. This gives D(u) equal to D(v) at least three units below the original height. Apply induction and then one split to restore P on both sides.

In the mixed case a = S(u) and c is saturated, so u is non-bare. A split before the step on a a is impossible by the class distinction. Afterwards the argument comparison requires A(a) equal to c. For a non-bare t and any shape T,

    r(T(t)) = r(t) + d(T),

where d counts left edges down to the first leaf. This follows along the spine since the operator always has positive rank. As d(A) > 0 and r(a) = r(c), this mixed case is impossible. Exchanging the sides covers the other order.

**Cancelling P.** A proof comparing S(a) with S(c) gives a strictly shorter proof comparing a with c. A split suffices. For a fresh test compare S(a) z with S(c) z. At rank zero for a both a,c are P. Otherwise D(a), D(c) are saturated. At the first split, if neither side has stepped we have a shorter comparison of S(a) and S(c), to which we apply height induction. A step on just one side is impossible by the class distinction. Two steps give the diagonal comparison with smaller height by restoring all subsequent prefix moves. Use diagonal cancellation. This proves the assertion for the full conversion criterion.

## 2. Bound the two clocks

A core means R u. A proof comparing R u and R v consists, until its first split, of steps on these cores alone. The right premise compares Aⁱ(u) and Aʲ(v) for some natural i,j. Conversely any such equality suffices. This is the special case of [C006](../research/claims/C006.md) with one unary update.

For every closed u, A²(u) belongs to H. Indeed A(u) is non-bare, and applying a nontrivial shape to a non-bare word gives a saturated word. For h,k in H, equal T(h),T(k) yield equal h,k with no height increase. At a fork the two operators are saturated. Use splitting and descend along the left children.

Consequently cancel common outer A factors in the right premise as long as both exponents exceed two. The new comparison still has a strictly shorter proof than the original. Thus it suffices to consider pairs i,j with

    min(i,j) ≤ 2,    r(Aⁱ(u)) = r(Aʲ(v)).

These are effective and finite. Try each of 0,1,2 on the short side in either order. On the other side try zero and then the arithmetic progression starting at r(A(v)) with positive difference d(A), exchanging u and v if necessary. There are at most twelve candidate pairs, counting repetitions. The progressions apply after one update even for a bare input.

For example A(t) = t t gives R P equal to R (P P) with clocks 1 and 0. Rank alone cannot reject mismatches at a core since every core has rank two. With the same A, compare R (P P) and R (P (P P)). The exponents must differ by one, so one compares D(R) with S(R), or further matched updates. D(R) is saturated and S(R) partial. Any further pair of updates cancels by diagonal cancellation. The second comparison therefore fails.

## 3. A finite comparison graph

Use one pair of **closed** words at a vertex, without an oracle for equality. The probe lemmas above eliminate fresh tests. In particular, probes do not generate vertices. There is no claim that every open saturated word of rank two is a core. For example P z z is not one. Success and rejection are terminal. Alternative clauses are joined by “or”, and the comparisons within one clause by “and”.

1. Accept identical words. Reject unequal ranks or different classes. For partials compare the stored words.
2. A saturated word has rank two exactly when it is a core. Indeed it is either a core, a shallow S(a) b with a non-bare, or h t with h saturated. The latter two have rank at least three. At cores use Section 2, with one alternative for each candidate pair.
3. For h t and k w with both prefixes saturated compare h with k and t with w.
4. For S(a) b with a non-bare against k w with k saturated, compare D(a) with k and A(b) with w. Treat the other orientation in the same way.
5. For two shallow S(a) b, S(c) e with a,c non-bare allow two alternatives. Compare S(a) with S(c) and b with e, or compare D(a) with D(c) and A(b) with A(e).

Every alternative suffices by congruence and head steps. Conversely a proof at a nonterminal vertex gives an alternative whose children have strictly shorter proofs. For steps 4 and 5 follow initial head steps to the first split. The prefix of a shallow word is a partial before its first step and saturated afterwards. Thus a shallow word must step against a saturated prefix. Two shallow words must either both step or neither step. Restore any further moves on the left premise. No test can precede the split. Sections 1 and 2 supply the other cases.

To get a finite graph we perform the following **preparation** on the initial pair and on each requested pair, before creating vertices. A shape factor comes from the finite set of subtrees of A and D, including the identity. Represent words by finite compositions of factors on a subtree of either initial word. The representation is closed under taking subtrees. A subtree of T(U) is inside a copy of U or has the form T′(U) for a subtree T′ of T. For the initial words take zero factors. Rules 1 and 3 take subtrees. Rule 2 first takes the two state subtrees, then applies copies of A. Rules 4 and 5 take subtrees and, at most, apply one A or D per child. They **never** enqueue the full intermediate term D(a) A(b). The split has already separated its two children. Thus every requested side has such a representation by induction on the number of requests. This invariant is not required of arbitrary head reducts. In particular the infinitely many terms R Aⁿ(P) of rank two present no problem. Preparation itself takes only subtrees.

Discard identity factors. Incorporate up to two innermost factors into the base, stopping as soon as the base is saturated. There are only finitely many possible enlarged bases. Whenever any factors remain the enlarged base is saturated, since one factor gives a non-bare word and two give a saturated word. Compare ranks and reject any mismatch. While **both** representations have remaining factors, split their outermost applications and prepare both child comparisons. This is exact by Section 1 because both operators are built over saturated bases and still saturated. This preparation terminates by decreasing actual tree size at every split.

When one side has no remaining factor, its rank is at most the maximum rank M of the finite enlarged bases. The other rank agrees. Each remaining factor increased that rank by at least one. Thus at most M such factors remain. Only finitely many representations reach a vertex. For an explicit uniform bound, put L = 2 + M. Every prepared side then uses at most L nonidentity factors on an initial subtree, including absorbed factors. Taking a subtree cannot increase that count. Each single rule other than the core rule adds at most one factor. In a core request the shorter side adds at most two. Its resulting rank is bounded by N, the maximum rank among all chains of at most L+2 factors on initial subtrees. Each update strictly increases rank, even from rank zero, so the other side adds at most N factors. Hence L+2+N bounds all requests before preparation, and preparatory splits never increase this number. This is a bound on requests, not on arbitrary reducts.

Compute the least set of successful vertices. Start from successes and repeatedly insert a vertex when all children of one alternative have been inserted. Interpret preparation splits as finite conjunctions. A rejected child invalidates its alternative. This process terminates on the finite graph. Rebuilding successful clauses gives weak convertibility by induction on insertion time. Preparation uses congruence. Each core step is a weak step, and rules 4 and 5 use at most one root contraction on each side followed by congruence. Every weak step is sound for βη. Every positive comparison enters the set by induction on its proof height, since the necessary clause admits shorter proofs and preparation does not increase height. In particular a circular obligation without a finite proof cannot establish equality.

This gives a uniform procedure without expanding to an unbounded search for a common reduct. It uses the unary dependence of the update in the factor argument. There is no conclusion for arbitrary binary bodies.
