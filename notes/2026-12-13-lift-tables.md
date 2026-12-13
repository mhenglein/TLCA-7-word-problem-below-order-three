# What a recursive comparison requires of one finite table

13 December 2026 · [A046](../research/approaches/A046.md) · ordinary proof

Take the two-name rules of [C035](../research/claims/C035.md). Fix a finite alphabet of proper atoms containing all those needed below. Say a collection of ordered pairs **has a certificate** if a single deterministic finite bottom-up table on these atoms and variables 0,1 reads both failure predicates of [Two.Blocks](../formal/FrontierResearch/Two.lean#L135) and forbids every listed pair. The table assigns a state to each leaf and combines states by a total binary operation. Its negative predicates are a set of states N for marked failures and a set of state pairs F for failed comparisons. Require the rules on all words of this alphabet. For the unrestricted index type in Lean, send all other variables and all other atoms to an extra absorbing state. Forbid no judgment containing it. Every premise of a judgment in this alphabet remains in it, so this extension satisfies all global conditions.

Let b be a nonempty application tree over x,y. Choose **one** row. P is the single proper binary atom given by that row. Set R = P P and f(t) = b[P,t]. Take any two closed words u,v.

| Definition | Necessary and sufficient collection of argument failures |
| --- | --- |
| P x y = (x x) b[x,y] | (fⁱ(u), fʲ(v)) for all i,j ≥ 0 |
| P x y = (x x) b[x,y] x | (fⁿ(u), fⁿ(v)) for all n ≥ 0 |

**Theorem.** The singleton (R u, R v) has a certificate if and only if the indicated collection has a certificate. Both directions preserve the alphabet and are effective given a witness. The new table may have more states.

Compare [C006](../research/claims/C006.md) and [C011](../research/claims/C011.md). Each theorem characterizes actual equality by a collision. Here we compare the existence of **finite proofs of failure**, making no assumption that they cover all inequalities. For example, we can prove the inequality of two calls whose arguments double at every step and which both accumulate arbitrarily many extra arguments. Section 5 gives the example.

## 1. Necessary failures

Write s # t for a forbidden pair. A split at two applications requires at least one forbidden pair of corresponding children. Either head step must preserve #. The only identical pairs needed below are P against P and R against R. Both are closed. By [Two.mixed_iff](../formal/FrontierResearch/Two.lean#L128) both have a D proof and cannot be forbidden.

In the first row, take i steps on the left and j on the right. Split the resulting pair. Its left children are both R, so the right children must be forbidden. In the second row take n steps on each side. On each word this adds n separate final copies of P. Split n times. Each split must keep the left children because the final arguments coincide. Split once more to get the required pair. The original table works simultaneously in every case.

## 2. Storing the step counts

Assume now that one table q certifies the indicated argument failures. Substitution into the fixed tree b induces a function h on the finite states with q(f(s)) = h(q(s)). Put a = q(u), c = q(v). The sets

    A = { hⁱ(a) | i ≥ 0 },   C = { hʲ(c) | j ≥ 0 },
    Z = { (hⁿ(a),hⁿ(c)) | n ≥ 0 }

are computed by iterating until repetition. Keep the given failures. We may add new relations as long as every required premise is handled in the union. A finite list of extra finite state components can be read by the product table.

In the first row add R s # R t whenever q(s) belongs to A and q(t) to C. Neither side is ready. Each head step stays in the relation. The split is covered by s # t, since every pair in A × C is forbidden in the given table. The shapes and memberships are finite state tests.

In the second row write W(s,i) for R s followed by i separate copies of P. Add

    W(s,i) # W(t,j)    if there exists (p,r) in Z with
                        q(s) = hⁱ(p) and q(t) = hʲ(r).

These two words are unready. The unique head step W(s,i) → W(f(s),i+1) preserves this condition and likewise on the other side. If i,j are both positive, a split needs the pair with counts i−1,j−1. The witness becomes (h(p),h(r)) in Z. If both vanish, s # t by the given table. If only one vanishes the left children are R and some W, in one order. Sections 3 and 4 below give those failures.

There is no count bound hidden in the rule. Parse the exact R prefix on the left spine, store q(s) at R s and the identity map of the state set. On each further argument equal to P, compose with h. Other continuations leave this shape. The first argument after R is always s, even if it too is P. There are finitely many maps of the state set to itself. The test for a joint witness in Z is thus finite. The added relation includes R u # R v by taking n = i = j = 0.

## 3. Separating a variable head

For the second row only, call any R s with any number of further arguments **a call**. Denote the class by L. Every call is unready. Its only head step inserts the extra P immediately after the updated argument, leaving all further arguments fixed. The left child of a call is R or another call.

Write V for a variable followed by any number of arguments. Use the following additions, together with their reversals. Each displayed letter i or j in an argument position denotes a single variable, 0 or 1.

* Add to N every V with head 0, or with at least one argument and last argument exactly 0.
* Forbid V against P, R and every call.
* Forbid P i against any V whose last argument is a variable different from its head.

The N condition never includes the variable 1. At a split keep the left child for head 0 or the last child for a final 0. No head or ready rule applies.

For V against a call or R a split retains the left children. A split against bare P is impossible. Only a call can step, and it remains a call. If opening R, the new pair is a variable-headed word against R 0. Opening P yields a word with head 1 and last argument 0 against P 0. Both comparisons are among the additions. In the P i case a split retains P against the variable-headed prefix. There are no steps, and **each** choice of permitted name marks either the head or the last argument of V with 0. The N condition therefore handles both choices without further comparison.

## 4. The unmatched arguments

Add the following comparisons and their reversals. The letter l denotes any call, with a separately chosen call for each occurrence. In the last two rows the right word must have at least one extra argument after its first call argument.

| Left | Right | Required failure at a split |
| --- | --- | --- |
| P | R or l | No split |
| P i | R | i against P |
| P i | l | P against R or a call |
| P i j | l | P i against R or a call |
| R | l | P against R or a call |
| R i | l j | R against a call |
| l P | l j | P against j |

In a row with R on the right, a probe of the right side gives R 0, a call. A probe of P or P i on the left gives P 0 or P 1 0. In a row with R on the left, probing gives R 0 against a call ending in the extra argument 0. Renaming preserves the call class. These statements cover all ready cases and both choices of permitted name, since the comparison of the collapsed probes suffices.

For head steps, the step on P i j gives (i i) b[i,j] i, a member of V. The step on R i in the penultimate row gives (R f(i)) P. A step of any call preserves its extra arguments in order. Thus all steps and all splits are covered. Here are explicit transition instructions for all added tests. Keep q, and the following further components. At each application consult only the states of its left and right children.

1. Store the exact leaf symbol or a nonleaf marker. Store the head variable of a variable-headed word, or none. At a leaf this comes from its symbol. At a fork inherit the left head. Store the last argument's leaf symbol if it is a leaf, taken from the right child, and none otherwise.
2. At leaves all composite shape flags are false. At a fork set R for two P leaves. Set call if the left child is R or a call. Set the flags for P i and P i j when the left child is respectively P and P i and the right is a variable. For R i, l j and l P test the indicated left flag and the right leaf. The head and last fields supply the N tests and the variable conditions of Section 3.
3. For W store an absent marker at leaves. When the left child is R store the right q state and the identity transformation. When the left has a W record and the right is P, keep its recorded state and postcompose the recorded transformation by h. Otherwise store the absent marker. These two nondefault cases are disjoint. For the first row of the theorem use only the R prefix and the right q state, with no continuation rule.
4. Read the new pairs by the comparisons above, in union with the old predicates on the q fields. Take all tuples reachable under these transitions. This is a finite set with a total binary operation. All instructions are mechanical, including computation of Z by repetition.

The two auxiliary predicates are now closed under every failure obligation, including when one count has reached zero and the other has not. The verification never needs y to occur in b or x to occur in b. This finishes the sufficiency proof.

## 5. Two growing arguments

Use the second row with b = y y. Write d(t) = t t. Let M x = x x and Ω = M M. Use u = Ω and v = Ω Ω. The n-th arguments are dⁿ(Ω) and dⁿ⁺¹(Ω). The numbers of copies of Ω are 2ⁿ and 2ⁿ⁺¹. The following table description certifies all these comparisons simultaneously.

Let T be any tree made by application from leaves Ω. Give it the parity of the number of edges to its leftmost Ω, treating Ω itself as a leaf. Forbid any two T trees with different parities. If both are forks of this grammar, their left children have different parities. If one is the leaf Ω and the other a fork, their left children are M and a T tree. To cover this case put B equal to Ω followed by any number of arguments. Every T is in B. Every B is unready with sole head step back to itself.

Use empty N. In addition to the parity pairs forbid the following pairs and their reversals, writing V as before.

1. Variable-headed words with different head names.
2. V against B or M.
3. M 0 against a variable-headed word with head 1.
4. M against B.
5. M 0 against B with at least one extra argument.

Here is the check. In row 1 split to the head side whenever possible. In row 2 a split keeps the left children, since the left child of B is B or M. Probing M gives row 3. There the split keeps M against V, while the head step gives 0 0 against a word with head 1. In row 4 no split is possible. The probe gives row 5. Its split keeps M against B, and the step on M 0 gives row 2. The only other steps are the loops on B. For the table, use the leaf and head fields of Section 4. At an application flag Ω for two M leaves, B for Ω or a left B, an extra argument for a left B, and M 0 for exactly those two leaves. Store parity zero at Ω. When both children have a parity, flip the left parity. In all other cases store no parity. Leaf symbols have none of these extra flags or parities. This suffices for every row.

Consequently the second row of the theorem gives a finite certificate for the original two calls. The first row would give equality on these very arguments since d(u) = v. The example shows why two unbounded counts and exponential growth, without another obstruction, do not disprove finite coverage.

The unresolved case is a family of argument failures for which **no common finite certificate** exists. Even a separate finite certificate for each n would not suffice to apply the theorem to all n.
