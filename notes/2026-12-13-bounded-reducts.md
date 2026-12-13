# A bound on all comparison paths

13 December 2026 · [A027](../research/approaches/A027.md) · ordinary proof

Let D x = x x. The word D D steps to itself. Its translation has only one β reduct up to bound names, although it never normalizes. Let C x y = x (x y) and K x y = x. The comparison of C K with K K forces infinitely many **indexed** pairs of variables. Both examples have finite comparison graphs when we identify pairs differing only by a common renaming of variables.

**Theorem.** Suppose the two input translations M and N have bounded sizes among all their forward β reducts. Write A and B for the respective maximum sizes. Form the graph of every possible premise of the [four comparison rules](2026-12-13-extensional.md), including both children of every available split. In every reachable pair, the two translations have sizes at most

    A + 2B + 2     and     B + 2A + 2,

respectively. Thus this graph is finite up to simultaneous renaming. Every unequal pair under the hypothesis has a [certificate with shared names](2026-12-13-names.md).

Size counts one node for a variable, one for an application and one for a binder. β reduction is allowed in every context, including under a binder. The promise concerns all finite paths of β contractions with no η steps. The comparison itself decides unrestricted βη under the promise. The inputs may be open. Bounds, when they exist, need not be provided to the algorithm.

## 1. How much can one side consume?

For a term T write h(T) for the largest size of a term reachable by zero or more β steps, when that size is bounded. In particular h(T) ≥ |T| ≥ 1. Work up to bound names throughout. Three facts follow.

- Contracting in T cannot increase h, since every later reduct was already reachable.
- Passing to either child of an application lowers h by at least one. One can carry out every reduction of the child inside the original application, keeping the other child and the application node.
- Passing from λx.U to U[x := a] for a fresh variable a lowers h by at least one. Choose x distinct from all other free names and rename inner binders to avoid a and x. Every reduction of the opened body can be performed with x in place of a under the original binder. The enclosing binder contributes an extra node. This also covers an unused binder.

All three transformations preserve boundedness. Free renaming by an injection preserves h because its restriction to any finite set of names extends to a bijection. A β contraction introduces no new free name.

Write each current side in the form

    S a₁ … aₙ

where the aᵢ are distinct variables absent from the free variables of S. Parentheses associate to the left. This is an auxiliary decomposition of the translation. S need not be the translation of a word. Initially take S = M on the left and S = N on the right with empty lists. Choose the decompositions along a path by the rules below. They need not be unique or maximal. Even if S itself ends in an application to a variable, leave that application inside S. We need the existence of one decomposition with the stated bounds at each node. Different paths reaching the same pair may supply different decompositions.

- A probe raises all free names and appends one more fresh variable. It preserves h(S).
- A word head step is one or two β steps in the translation. Track each β step separately. A contraction within S leaves the suffix unchanged. The only other possibility is that S is a lambda and consumes a₁. Now shorten the list by one and take the opened body as the new S. This lowers h by at least one. In either case the remaining names still satisfy the condition.
- Taking the left child of an application removes the last suffix element if n > 0. Otherwise it replaces S by its left child and decreases h. Taking the right child always permits an empty new suffix. The new term is a variable of h = 1 when n > 0, and a right child of S with smaller h otherwise.

These choices apply even when a name retained by the left side is also present in the right side. No variable is replaced by a compound term on entering the body in the second case.

## 2. Why the suffixes stay bounded together

Let the current decompositions be S with n trailing variables and T with m. Along every path, at the ends of rule applications we have

    h(S) ≤ A,        h(T) ≤ B,
    n − m ≤ B − h(T),      m − n ≤ A − h(S),
    min(n,m) ≤ 2.

The statements hold at the start. A head step on the right can increase n − m by one per variable consumed, paid for by the corresponding drop in h(T). The reverse difference cannot increase. The left case is symmetric. For a split to left children, the two lists both shorten if possible. If only one shortens, the positive difference decreases and the reverse difference stays nonpositive. The two upper bounds are nonnegative and never decrease. For a split to right children both lengths become zero.

Only a probe can increase the minimum. It adds one to each length and preserves both differences. A probe requires a ready word on at least one side. That word has at most one argument on the spine leading from the root to its leftmost leaf. Translation preserves applications and gives every atom a lambda at its root. Each of the n listed arguments contributes one distinct application node on that spine. Hence n is at most the full spine length, regardless of any additional applications in S. In particular the ready side has suffix length at most one before probing. This proves the last bound and completes the induction.

It follows that n ≤ 2 + B − 1 = B + 1 and m ≤ A + 1. Each trailing variable contributes two nodes, including its application node. Using |S| ≤ A and |T| ≤ B gives the asserted bounds.

## 3. The finite computation

Identify pairs under joint bijective renaming of free names. To compute a representative, visit the left word, then the right word, each in left-to-right order, giving names consecutive numbers on their first occurrence. Word sizes are bounded by their translation sizes. The atom alphabet is finite because no new atom enters a premise. Hence the number of reachable representatives is finite. Splitting and stepping commute with simultaneous renaming. A probe need not commute with the original numerical permutation ρ. On the result instead use the bijection 0 ↦ 0 and i+1 ↦ ρ(i)+1. It carries the two probes to the probes of the renamed pair. Thus the successor classes are independent of the chosen representative.

Compute all successors from each new representative until none are new. Then mark the equal-variable pairs. Repeatedly mark a parent if both children of its split are marked, if a successor by one head step on either side is marked, or if its legal probe successor is marked. Stop at closure. Marking is exactly existence of a finite proof, by induction on insertions and in the other direction on proof height. The graph includes all options even at a node already known to have a proof. By [C019](../research/claims/C019.md) this decides βη equality. The search need not compute h.

On an unequal input take every unmarked pair and all its simultaneous renamings. This is a failure relation. All premises remain in the graph and an unmarked split has an unmarked child. It has a shared-name certificate. Use a separate tag for each subword on the list up to renaming, with the ordered list of its distinct free names as slots. Also include the variable and all atom tags. Send all other words to a tag with no names. For each application check whether the child tags and their common pattern give a listed word. If so return its tag and the corresponding list of names. Otherwise use the extra tag. Because all subwords were included, induction shows that the listed tags and fillings represent exactly their intended words. Forbid the pair patterns of the unmarked representatives. These are exactly the desired renamings.

The size promise is sufficient even for cycles. It holds, for instance, on any two trees whose β reductions always terminate, since finite branching then makes their entire reduction trees finite. For C K and K K, the only contractions after the initial outer one are projections on an argument or a variable under binders. None can sustain an infinite reduction. For D D the single possible β contraction reproduces the original term. The [unbounded projection obstruction](2026-12-13-states.md#5-two-closed-words-refute-coverage) therefore disappears with shared names. In contrast, for P x = x x x the terms P P followed by arbitrarily many copies of P are reachable by head steps. Even joint renaming cannot bound that graph. The [ten-state certificate](../experiments/records/E007.md) handles its inequality with D D by identifying different closed trees.
