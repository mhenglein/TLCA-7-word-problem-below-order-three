# The finite test with two names

13 December 2026 · [A045](../research/approaches/A045.md) · ordinary proof

The [two-name theorem](../research/claims/C035.md) gives two kinds of finite proof. E is a test on one marked word. D compares two words. Here is an exact finite computation of the negative answers that **one given table** can certify. We also prove that a missed inequality would force an infinite sequence of distinct missed judgments. Ordinary cycles of failures are insufficient.

## 1. Which witnesses count?

Fix any finite alphabet Σ of proper unary and binary atoms. Words are application trees on Σ and variables 0,1. This language is closed under all premises of the [two systems](../output/pdf/two.pdf). For a marked test write mᵈ for the variable map taking d to 1 and the other variable to 0. Let c take both variables to 1. Put ask(w) = c(w) 0.

A table has a finite nonempty set Q, a state q for each leaf and a total operation · on Q. Use q(s t) = q(s) · q(t). Choose a subset N of Q and a relation F on Q², writing N(w) and s # t for membership on states. The following obligations are required for **all** words over Σ and the two variables.

* N excludes variable 1. At an application in N at least one child is in N. A head step preserves N. For a ready w in N, also N(w 1).
* No variable is forbidden against itself. A forbidden pair of applications has at least one pair of corresponding children forbidden. A head step on either side preserves #.
* If s # t with a ready side, then **for each** d in {0,1} at least one of the following holds.

      N(mᵈ(s)),    N(mᵈ(t)),    ask(s) # ask(t).

The last alternative is independent of d. The two N alternatives for d = 0 and d = 1 need not refer to the same side. A table with valid N,F certifies the judgments it forbids. These predicates extend by false off the alphabet and the two variables, giving [Two.Blocks](../formal/FrontierResearch/Two.lean#L135) on unrestricted words. Indeed a head step, split, mark or probe on words in the language stays in it. Thus the two exclusion lemmas in that file apply. A forbidden closed comparison is a true inequality under unrestricted βη.

## 2. Exact records from a table

Discard no state until computing the following closure. Record

    (q(w), q(m⁰(w)), q(m¹(w)), q(c(w)), r(w)),

where r is 2 for a bare binary atom, 1 for every other ready word and 0 otherwise. Start with the explicit records for the two variables and the atoms. Combine two records by · componentwise in their first four positions. The result has r = 1 if the left record has r = 2 and r = 0 otherwise. Iterate to closure. Each inserted record has a witness by construction. Every word gives a record by induction. There are at most 3|Q|⁴ records. Keep just the reachable first states S. This is closed under ·. In a record of w the state of ask(w) is the fourth coordinate multiplied on the right by q(0).

Compute H ⊆ S² for head steps. For each unary atom U and p in S, insert (q(U)·p, b[p]) with b its body. For each binary C and p,t in S, insert ((q(C)·p)·t, b[p,t]). Here b is evaluated by the table, using the same state for every occurrence of an argument. Close under (p,p′) ↦ (p·t,p′·t) for every t in S.

These are exactly the pairs of states on single head steps. To realize an insertion choose one word per supplied argument and reuse it on every copy. Even an erased argument has a witness. For the last closure attach the same extra word to both ends of an actual step. Conversely every head step starts at a saturated prefix with some further arguments. The prefix gives an initial pair and each further argument uses one closure operation.

## 3. The largest valid certificate

Compute positives U ⊆ S and V ⊆ S² from the empty sets. Here a positive is a state or state pair still possible in this calculation. It is not a conclusion about the equality of its representatives.

1. Add q(1) to U. Close U under ·. For (p,p′) in H, if p′ is in U add p. For a record with ready tag and first state p, add p if p·q(1) is in U.
2. Add (q(i),q(i)) to V for each variable i. From (p,t),(a,b) in V add (p·a,t·b). For (p,p′) in H, use (p′,t) in V to add (p,t) and use (t,p′) in V to add (t,p).
3. Use each ordered pair of records having at least one ready tag. Suppose there exists **one** d with the two corresponding mᵈ coordinates in U. If the pair of ask states belongs to V, insert the pair of first states in V.

Continue until stable. There are at most |S| + |S|² insertions. In fact U can be completed before V. Return the complements of U and V on reachable states as N,F.

**Proof.** The obligations of Section 1 hold exactly when the complements are closed under the insertions. Each implication is obtained by contraposition. At a split arbitrary reachable child states have independent word witnesses. A step record can be used with any word on the stationary side. For the last insertion realize the two records separately, keeping **all coordinates together within each record**. This gives one actual pair with the indicated readiness, marks and probes. There is no freedom to switch words between those tests. Conversely every step and test on words supplies the required finite records. This proves the equivalence.

The least positive closure is contained in every closed pair of positive sets, by induction on insertion. Its complements therefore give simultaneously the largest possible N and F on this table. This is a terminating test for the given table. A table that fails to certify the input gives no positive answer about that input.

## 4. What a missed inequality would require

Call a judgment covered if *some* finite table certifies its failure. Call it missed if it has no finite proof and is not covered. Fix the alphabet throughout. The following argument applies to both judgments together.

**Finite unions.** A finite collection of certificates can be combined in a product table by lifting and taking the union of their N and F sets separately. Every forbidden judgment inherits all its obligations from a component in which it was forbidden. In particular, both choices of d remain covered. One can also recognize any finite list of exact words in a table. Keep each subword of a listed word as a state and a default state for the rest. At application return the exact listed subword if the two child states form it, otherwise the default. Induction proves that every listed state has just its intended word. Take a product to keep these distinctions alongside existing certificates.

**Rule instances.** For E take the axiom at 1, the split at an application, each head step and the test at a ready word. For D take the axiom on identical variables, the split at two applications, each left or right head step, and both tests at a ready side. Each choice of d is one rule with three premises. Applicability depends only on the conclusion and the rule's side conditions, never on provability of the premises.

**Finite extension.** Consider a finite set B of judgments. For every judgment in B and every applicable positive rule at that judgment, suppose one of its premises is either in B or covered. An initial rule with no premises makes the condition impossible. Then all of B is covered. Indeed, each word has only finitely many applicable rules, counting the two d choices separately. Take the product for the finitely many covered boundary premises chosen above, or a trivial table with empty failures if none were chosen. Distinguish all the words in B as well, including every subword of every such word in the exact recognizer. Add B to the negative predicates. The rule condition is precisely the missing negative obligations, and enlarging the predicates cannot invalidate an obligation at an old forbidden pair or word.

**Path lemma.** Call a positive rule live if none of its premises is covered. Between missed judgments draw an edge from a conclusion to any missed premise of a live rule. If any missed judgment exists, it starts an infinite path of **pairwise distinct** missed judgments.

To prove this, suppose the set reachable from one missed judgment by such edges were finite. At each vertex a rule that is not live has a covered premise. A live rule must have at least one missed premise. Otherwise all its premises have finite proofs, hence so does its conclusion. An axiom cannot occur here because it would prove the conclusion. The missed premise belongs to the reachable set. Finite extension now covers the entire set, a contradiction. Thus the reachable set is infinite. Every vertex can be reached by a simple finite path, by removing repetitions. Each vertex has finite branching, so the tree of these simple paths has an infinite branch. For instance, repeatedly choose a child having infinitely many descendants.

Along this path sizes eventually exceed any given bound because the alphabet is finite. The path stays in D or switches to E once and stays there. Each live rule on the path has **all** its premises surviving the test of Section 3 for every finite table. An arbitrary infinite computation does not imply these conclusions.

## 5. A positive control and the remaining question

Every unequal closed pair satisfying the [bounded β-reduct hypothesis of C023](../research/claims/C023.md) has a certificate as in Section 1, with just two fixed names and no slots for further names. We use the path bound from C023, not the separate shared-name program of C022. Let A,B bound the β reducts of the two translations and put L = max(A + 2B + 2, B + 2A + 2).

**Renaming.** Any map on free names preserves all possible sizes of β reducts, even if two names become one. Work capture-free, choosing bound names away from the finitely many names in use and their images. A position is a β redex exactly when it is an application with a lambda on the left. Free renaming preserves and reflects this shape. Contraction at that position commutes with free renaming up to bound names, since the contracted substitution is for a bound name. Thus the same sequence of positions is possible before and after the map and gives the same sizes. This argument only concerns β.

**The D part.** At each D vertex keep an ordinary four-rule vertex and one map from its free names onto the names used there, so renaming its sides gives the two D words. Start with the original closed pair. Mirror a split by selecting the same children, and a head step by stepping the same prefix. Atoms, their argument positions and readiness do not change. To follow the D premise of a test, take an ordinary joint fresh probe, sending the new variable to 0 and every shifted old name to 1. These are exactly the two ask words. This construction uses all possible premises, without requiring successful proofs.

In fact every β reduct of either ordinary side has size at most L. The [path proof of C023](2026-12-13-bounded-reducts.md#1-how-much-can-one-side-consume) writes the left translation as S followed by n distinct fresh variables with h(S) ≤ A and n ≤ B + 1, where h bounds all β reducts. Any further β step either contracts in S or consumes its first trailing variable. The latter opens a binder with a fresh name. In both cases h(S) does not increase and n cannot grow. Thus h(S) + 2n bounds all such sizes. The right side is symmetric.

**The switch and the E part.** For the E premise of a test take the corresponding ordinary side at its D conclusion, before probing. Compose the current map with mᵈ. The resulting marked word w is exactly that premise. By renaming, all β reducts of its translation have size at most L. Now start the ordinary four-rule comparison of w with itself. Maintain equal copies of a word v and a map f sending v to the current E word. Mirror a head step by stepping both copies in turn, and a split by choosing the same child on both. At a ready E test take an ordinary joint fresh probe. Define the new map by 0 ↦ 1 and i+1 ↦ f(i). This sends the probe to the current word applied to the fixed variable 1, even if that name was already present. By C023 the sizes on this self-comparison are bounded by 3L + 2. Renaming preserves size, giving one bound for every E path. Over the two names the entire graph is now finite. The path lemma excludes a missed inequality.

In particular C K versus K K from [C021](../research/claims/C021.md) is covered. The two translations have bounded β reducts since after contracting the initial applications only finitely many projections remain. A loop like M M with M x = x x also has a single β reduct up to bound names. The boundedness assumption fails for P P with P x = x x x, which can grow arbitrarily many arguments.

For every finite k take the product of all tables of size at most k, up to numbering. Its negative answers include the answers of every component. A missed judgment has a positive insertion in every such product but no finite proof. Conversely this describes exactly the missed judgments. No bound on k is known. [Issue 114](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/114) asks whether a closed unequal pair can start such a path. A positive coverage theorem would decide the original question by enumerating finite tables and finite D proofs in parallel. Refuting coverage would refute this strategy only.
