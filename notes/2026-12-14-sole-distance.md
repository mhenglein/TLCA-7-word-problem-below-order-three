# Use a distance to the exceptional constants

14 December 2026 · [A289](../research/approaches/A289.md) · ordinary proof after [independent review](../reviews/sole-distance.md)

Write L(U)=(y U) y, x⁰y=y and xᵐ⁺¹y=x (xᵐy). The notation Lᵖ means p iterations on the body, with p positive. In child addresses below we spell out “left” when there could be ambiguity.

**Theorem.** Let d≥3. Take V₃,…,V_d independently from

    x,   y,   Lᵖ(x),   Lᵖ(xᵐy)      (p,m≥1).

There is a uniform decision for full untyped βη conversion between two arbitrary finite nonempty application trees on the single letter

    P x y = x A(x,y),       A(x,y)=y x x V₃ … V_d.

If all nonleaves are Lᵖ(x), use the [distance to a prefix](2026-12-14-sole-reentry.md). That distance fails when new prefixes occur inside a request. Assume now that a power xᵐy occurs and write M≥1 for the largest m. The argument below also gives a second proof in the p=1 case of the [nested request paper](../paper/powers.tex). It dispenses with the descent through lower indices, the refined right observations and the analysis of phases.

## The idea

An exceptional constant in the finite comparison can be recognized up to equality. Every nonstack reaches one. A new request can copy its argument many times and can itself appear inside another request of the same index. But it cannot create a new constant. The shortest distance to an exception therefore increases by exactly one under a request, since the parameter itself is the left child. This single integer lets us synchronize two lists of contexts. Their entries need not agree.

## Products and addresses

Use the value syntax, products, Hⱼ, equations and observations of pages 2–5 of the [nested request paper](../output/pdf/powers.pdf). Only the tails have changed. We check those dependencies directly. In this argument a name is K, Q or positive Z. The literal constant set of a term consists of its K subterms, including below any unary name.

For two nonstacks all new bottom pairs contain both variables. The induction on the prefix sum is unchanged. It gives a rigid result and introduces no name. No existing literal constant is lost. In the mixed induction at nⱼ applied to a nonstack b for j>0, the spine starts with b · n_{j−1}, and a power xᵐy evaluates to a nonstack by the preceding stage. The first wrapping of x uses the same mixed product as the spine, then a rigid operator. Wrapping a power and every further wrapping use two nonstacks twice. The final application of n_{j−1} to the rigid body gives a single prefix on a rigid term.

In the reverse order the remaining nontrivial case is (σa) · nⱼ with j>0 and a nonstack. The inner xᵐy at (a,nⱼ) starts with a · nⱼ at lower prefix count, then uses nonstacks. The first wrapping of x or xᵐy gives Qⱼ on a rigid argument. Each further wrapping takes rigid v to Cⱼ(v)=Qⱼ(Hⱼ(v)). The second spine product is rigid, and the final application of a uses nonstacks. This proves totality and exact retention of the K of a mixed input.

For a formal rigid input z, Hⱼ(z) still introduces only requests Q_l with l<j, apart from constructors and stacks. For the induction apply n_t to a rigid value or a single prefix on it. At t=0 add a prefix. For t>0 the first product in the body gives J or Q_{t−1}. Each inner power iterates n_{t−1} on the input, either adding prefixes at zero or repeatedly giving one prefix on a rigid term. All the wrappings now use two nonstacks, so no new names are introduced there. The remaining application of n_{t−1} uses a rigid input. This proves the bound. No decrease inside **every** changed parameter is needed.

For the rules of K(i,j) the table on page 3 is unchanged **as a table of literal constant sets**. At j>0 further wrappings apply Cⱼ. At zero the first wrapping of a stack gives a prefixed nonstack, the next gives a Z, and further ones use Q₀. With nonstack input every extra wrapping still retains all its constants by the mixed case. A nonleaf is always a nonstack on two stacks after its first wrapping. Thus the third product has rigid result even at j=0, and a leaf there implies a fourth product. The rule roots are J and no product inspects a rigid interior. The exact value and confluence proofs on page 4 apply, also for projection with one K rule withheld. The conversion step uses [C121](../research/claims/C121.md) for this very alphabet.

## Exceptions and access

Choose b≥M+8 above the indices in the evaluated inputs. Use the allowed constants with j>0 and max(i−1,j)≤b and with j=0 and i≤b. Set E_s=K(1,s) for b−M<s≤b. All other allowed constants have definitions over this finite set. Do not open these exceptions during comparison.

Each E_s is equal only to itself among allowed terms. Here are the checks on the proof of pages 5–6. A nonleaf always gives a star on the left spine of a constant and of an H layer, and does not change the spine operator. The short parts have lengths d−1 and d−2 as before, with the same final star. The complete blocks W_t still end in t,t. Thus the alignment proof works even for M=1. Look at offset d−1 to separate the exceptions.

From E_s take a position Lᵖ(xᴹy). Its contribution is

    C_s^{p−1}(Q_s(K(s,s+M))).

Here are the exact offsets, counted by left choices. In each E_r the first short part has length d−1. At that offset follows F_r, and the first indices on this left path never exceed r. Thus the alignment lemma of the cited paper distinguishes the exceptions pairwise by the longer run W₀ through W_{r−2} of the larger index. If the chosen maximum is at position t, first take d−t left choices. At any positive intermediate offset h≤d−t the run for F_s starts at offset d−1−h from the current term. In any E_r this would be inside the first short part. The alignment lemma with q=s≥9 excludes this.

Now take the right child. Other arguments can and do have different constants. They are siblings discarded by these choices. The expression displayed above is the **selected argument alone**. Since C_s adds no constant, every rigid subterm of this argument reaches K(s,s+M) on the left. Its next constant is K(s+M,s−1), giving a run through W_{b−1} since s+M>b. Alignment would require a first index ≥b+1 in an E_r, which is impossible. For M=1, d=3 and p=1, the child Q_b(K(b,b+1)) even has a run through W_{b−2} at offset one, strictly inside the first short part of E_b.

From K(i,j) with i>1,j>b descend to K(i−1,j) using the maximum power. On this descent only K(j,i−1) and K(i−1,j) occur, and the latter leads left to K(j,i−2). When the first index reaches one, jump again. In that definition all first indices exceed b. Thus every rigid term from the first right choice onwards has the long run, at its first constant or the next. A prefix already differs in sort. An address to a literal occurrence uses child choices, taking the left child at any unary name and removing prefixes. Hence the walk avoids all exceptions up to equality after its start. Omit a fresh external constant rule on it and project any proposed finite equality to that atom. The other side must open an exception by closure. Avoidance forces this at the starting term, necessarily E_s.

Every allowed nonstack reaches an exception. First remove prefixes and follow left children until reaching a literal K. Continue left as on page 5 to F₁, stopping early at any exception. Its definition contains F_{M+1}=K(M+1,0) by the maximum tail. This in turn reaches K(M+1,M). Use the first row of the constant table M times, keeping the second coordinate M, to reach K(1,M). From K(1,s) with 1≤s≤b−M, jump to K(s,s+M), then descend to K(1,s+M). The second coordinate increases by M until it enters the exceptional interval. This also works for s=1 when no descent is needed. If M is already exceptional stop there. Every prescribed table reference is a literal occurrence and the paths just described use only allowed rules.

## A general comparison by lists of contexts

Give a stack infinite distance. For nonstacks put Δ(v) equal to the shortest number of child choices and prefix removals from v to any exception, stopping on first arrival. Count no cost for exposing J. Every path used by this test stays inside the allowed set. Breadth-first search therefore computes a finite natural number on every nonstack, by the access proof above. The distance is invariant under equality. Indeed at each equal pair, arrival at an exception forces literal agreement. Otherwise stripping a prefix or projecting to corresponding children preserves equality. Apply this to shortest paths in both directions.

Here are the distance laws. A prefix on a nonstack adds one. At J add one to the smaller child distance, ignoring a stack. Each Qⱼ or positive Zₖ adds exactly one to the parameter distance. The left child gives the upper bound. For the lower bound, starting at a unary name on a formal rigid input z, no K occurs outside z after any number of openings, child choices and prefix removals before entering z. Each defining context introduces none and substitution commutes with the operations. Every path reaching an exception must therefore enter a copy of z, and that costs at least one choice.

Every rigid subcontext of a formal definition on z without literal K reaches the hole by left descent. At J pass to the rigid operator, at Q or positive Z pass to the rigid parameter. Each step takes a proper subterm. With no K, only z can end the descent. A nonstack context consists of a rigid one under zero or more prefixes. Induction on this grammar, using the distance laws and the same parameter distance for every copy of z, gives

    Δ(D[v]) = w(D) + Δ(v).

Here w(z)=0. A unary name or nonstack prefix adds one and J adds one to the minimum nonstack child weight. Thus every nonempty layer has strictly positive weight.

To use finitely many contexts, start with a finite base set S consisting of the inputs, the allowed constants, all their definitions except the exceptional ones, and all subterms of these. Include positive Z and Q names appearing in S in a finite list of unary symbols, then close this list under the symbols in their formal definitions. The list stays finite.

* For Qⱼ(z), the computation uses Hⱼ on z and on J_zᵐ(nⱼ) for the first power wrapping, followed by any further applications of Cⱼ. No new index exceeds j and no positive Z occurs outside z.
* For Zₖ(z), put a=σᵏz, k>0. In A(a,n₀), the first wrap of x gives Zₖ(z). In xᵐy the first product is Z_{k−1}(z), and further applications of a use two nonstacks. Its first wrapping uses Q₀ on the resulting rigid term. Every further wrapping uses Q₀. All remaining operations with two nonstacks introduce no names. Thus no positive index increases here either.

A nonstack description has a base from S and a list of frames, outermost first. Frames are unary symbols, a single nonstack prefix, or J-rooted subcontexts of the finitely many unary definitions on z. Read a unary chain down to a J or the hole as a list. The J-rooted context is itself one frame. The hole uses no frame. Include the finitely many stacks in those definitions among the bases. Apply frames only to inputs of the required sort. A chosen child of J can be a stack, in which case drop the list. Otherwise replace the top by the frames of the indicated subcontext, leaving the same unexamined tail. A prefix pops. A unary symbol pops for a parameter comparison or is replaced by the frames for the chosen child of its definition. With an empty list use the base expression. Its literal children, parameter and prefix predecessor, when applicable, belong to S. A nonexceptional K can expose the children of its definition in S. Opening a unary name in S uses its formal definition with its parameter as base. Thus all basic transitions are effective. Each description has only finitely many successors. A bound on Δ bounds the list length and therefore the number of possible descriptions.

To see the exact action on the stored suffix, write D for a nonstack child context of the top J or opened unary rule. Its list is empty at z. At a prefix or unary symbol prepend that frame to the list of the predecessor or parameter. At a J use just its single J frame. Thus, by induction on the chain, decoding this list over a suffix for v gives D[v]. In particular even a J with several copies of z refers to just one suffix. Popping a common prefix or taking matching parameters uses the empty replacement. The input sort is preserved in this construction. No step consults the suffix while choosing the replacement.

Compare the two descriptions by the [basic rules and segment test](2026-12-14-sole-reentry.md#the-comparison-and-its-stopping-rule). Make two changes.

1. Reject each exceptional K against any different allowed expression. No nonempty frame list can denote a literal K.
2. Use Δ for every nonstack, including prefixed terms. A segment eligible for repetition has nonstack pairs throughout, equal distances on the two sides at each visit, and no distance below the one at its start. The equal ordered pair of top frames is required at the two endpoints. Never apply an early test of literal identity to a pair of nonempty lists.

For clarity, these are the only unpruned rules. Reject different sorts, compare stacks literally, strip common prefixes, accept identical constants, compare parameters of matching unary names, and otherwise expose J to compare both corresponding children of rigid terms. Include the exception test. They preserve the equivalence and every requested child of a true pair has strictly smaller minimum common reduct size. For the forced J case open first and repeat any prior parameter reduction in every copy. For matching names use either the surviving parameter or the left child of the opened root. Work with common reducts under the full rules for this measure.

In a proposed repetition segment, the distance of each original tail below its top frame is strictly smaller than the initial distance. At every visit including both endpoints the two side distances agree with each other and are at least their common starting distance. The ending distance may exceed the starting one. The tail cannot have been exposed, since the segment never dips. A transition to a stack is excluded. Thus the basic transitions use only the two top frames and their replacements. They can be repeated from the later endpoints. If a top J frame expects a rigid input, the matching top frame at the later endpoint has a rigid input too. A prefix can take any nonstack input. Every transition with an unexamined suffix is well sorted for the same input sort. Repeating the segment forever gives an infinite path of unpruned calls, impossible on a true comparison. Repeated whole descriptions can also be rejected by strict decrease.

If a path survives indefinitely, it consists of nonstacks with matching distance, since stacks terminate. Distances tend to infinity by finite descriptions at bounded distance and the repetition test. Eventually both lists are nonempty. At infinitely many times the current distance is a minimum over the remaining suffix. Two such times have the same two top frames, triggering the segment test. This proves termination and both implications by finite branching.

The method only needs finite contexts, access, separation and the distance laws. It makes no assumption that a new request in a parameter has smaller index. For unrestricted tails one must still justify the product, access and finite list of unary definitions. For example (y (y x)) y in a positive Z rule gives Z_{k+1}(z), defeating the stated finite list. No assertion follows for [the general problem](../research/questions/Q005.md). The decision proof is ordinary mathematics.
