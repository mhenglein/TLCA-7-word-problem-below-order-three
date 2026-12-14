# Stop at the last return below a finite proof ceiling

14 December 2026 · [A308](../research/approaches/A308.md) · proposed ordinary proof

Keep the notation, product, calculation of lengths and decision of [the length paper](../output/pdf/length.pdf). This argument relaxes the restriction on **where** a largest rise occurs. First assume the constants have been handled. The last section gives a sufficient test for that part.

## A conditional unary lemma

Use d≥3 and arbitrary tails without x x or y y. Assume that every opening has root J. Suppose there is a finite set of allowed constants containing the constants of the inputs, with an exceptional subset. All other allowed constants open using only allowed constants. An exception equals only itself over those constants, even with arbitrary unary symbols. Every nonstack over the allowed constants reaches an exception. Thus (1) and Lemmas 5–6 of the paper hold.

Suppose **some subtree** of a tail is (y^{D+1}x) y with D≥1 maximal among such occurrences. Write yᵃx for a nested application of a copies of y around x. Here D need only bound this kind of subtree. We need a bound on **every** new positive index. By the proof of Lemma 7 these can arise only in the last layer. At x=σᵏz, y=n₀, a chain applied to y either starts at a rigid nonleaf with at most h added prefixes or has form yᵃx. Only the latter can give a large index, namely k+a−1. For any positive rise its application to y is exactly one of the counted subtrees. Thus every new positive index is at most max(h,k+D). The displayed occurrence gives Z_{k+D}(z). The Q bounds are unchanged.

Choose k₀>h+2 above every Z index in the inputs and nonexceptional constant rules and with λ(k₀)=dk₀+d−1>(d+1)h. Write S_k for terms over the allowed constants with positive Z indices at most k+D−1. There is no bound on Q indices, stack indices or stored prefixes here. Projection can strip prefixes. It never combines the stored prefix with a new operand. A rule opening substitutes a rigid value into a formal context. All additions of names are accounted for by the formal rule itself.

**Claim.** For k≥k₀, if Z_k(r) and T are in S_k and equal, T has root Z_k and its parameter is equal to r. Thus the algorithm can cut at n=k₀+D−1, marking all k from k₀ through n. Its alphabet is contained in S_k for every such k. For actual comparisons take j₀ as in the paper to make the Q alphabet finite.

## Following one copy

Open Z_k(z) once. Follow a path in that right side to the chosen Z_{k+D}(z). We need the following properties after substituting any rigid r from S_k.

1. Every visited root is nonconstant, every constant remains allowed and Z indices are at most k+D. Each intermediate unary root is Q or Z of index below k. Leave a unary root on the left.
2. At any proper intermediate position equal to Z_k(v) the exposed left child is literally r. Ordinary equality suffices for this implication. Here v is arbitrary, with no assumption that it belongs to S_k. The right comparison in Lemma 6 replaces v by the projected left context on r before applying any weight law.

As on page 10 go right, left dk+d−t times, then right for a tail at position t containing the occurrence. Through these layers and the last spine the difference of right and left lengths for rigid children is at most h. Equation (2) excludes a match there. We reach the entire tail evaluated on x=σᵏz and y=n₀.

In this tail every nonleaf is a nonstack. Stripped lengths are at most h by induction on height. Prefix counts are at most h except for yᵃx, whose stripped value is z. Indeed a left n₀ adds a prefix. Every other application gives a rigid value and adds one to the stripped operator length. In particular every subtree containing the chosen occurrence has at most h prefixes.

Descend the syntax path. At each node we may start with its whole value or with initial prefixes already removed. Strip any remaining prefixes. For a left y simply continue with the operand. For a right y and a chosen descendant in the operator we have J with a stack child at prefix count zero, or a unary symbol at positive prefix count. Its operator contains the chosen occurrence, so the count is at most h. Use the left child to reach the stripped operator. Sort or Lemma 6 excludes a match to Z_k.

Otherwise the factors are nonstacks σᵘW and v, where W is rigid. The product has root J with left W. Its right length is ℓ(v)+du. Indeed each stripping step wraps the preceding operand in A(σⁱW,−). The first product adds one to stripped length even if its operator has prefixes. Every later product adds one. When W≠z we have u≤h, so the right length is at most (d+1)h. Equation (2) prevents a match. When W=z the left child is exactly the required parameter.

For a chosen occurrence in the operator go left. For one in the operand take right followed by du left choices. Each layer leads to the previous operand stripped. Only the innermost operand v may have prefixes. After the first product in each layer the right length at any later product is at most h plus the larger of ℓ(W) and the stripped length of the layer's operand. This follows by induction in the tail with two nonstack inputs. The left length is at least the latter operand length, so the difference is at most 2h. At the first product the right length is at most h unless the layer's operand was prefixed. In that case this is v containing the occurrence, with at most h prefixes. The right length is at most ℓ(W)+dh. All bounds are at most (d+1)h. A nonrigid right child cannot match. This follows one intact copy even when the product duplicated others. Stop at the chosen occurrence. The two properties follow.

## Descending from an unknown ceiling

Fix c≥0. Omit just the Z rules above c. Write ≈_c for finite congruence in this system. It implies ordinary equality. The same parallel proof and projection apply. Full-system exclusions and necessary conditions apply to ≈_c as well. We use the distances in the full system, without needing to compute them after deletions. An inert unary symbol can equal only itself at the root with ≈_c equal parameters. All Q rules and all constant rules are present. Prove the claim for ≈_c by downward induction on k. Above c use inertness. Take k≤c assuming the claim at every larger index.

Consider the path above. No proper intermediate term can match Z_l(v) under ≈_c for k<l≤k+D with v in S_l. Indeed all path terms belong to S_l since k+D≤l+D−1, and no intermediate root is that symbol. Apply the induction hypothesis for l. At the endpoint the induction hypothesis for k+D shows that no term in S_k can equal the endpoint, whether its symbol is active or inert.

Returns to the initial class are allowed. Take the **last** term along this finite path ≈_c equal to Z_k(r). This occurs before the endpoint. No later term can match any Z_k(v) from S_k under ≈_c. At a proper intermediate match property 2 gives literal left child r. Projection under ≈_c therefore gives v≈_c r, contradicting lastness. At the endpoint use the larger-index claim for proposed matches in S_k.

Suppose T in S_k is ≈_c equal to Z_k(r). Start at the last return and project the remaining nonempty address from T. Every unary symbol we leave on this path has an active rule, since positive intermediate indices are below k≤c. An inert root cannot match J or an active name. Until a first departure, the T side stays in S_k. To leave, it must open an exceptional constant or a Z_l with k≤l≤k+D−1. Every smaller Z grows at most to max(h,k−1+D), every Q produces Z only through h, and other allowed constant rules stay inside. No exceptional constant can match a path root by the constant hypothesis. The induction and last-return arguments exclude every larger l and every later match for k. The endpoint forces a departure. Thus T itself has root Z_k. Project at the original equality to compare parameters. This proves the induction.

Every finite congruence proof uses only finitely many Z rules. Pick c above them. The claim for ≈_c proves the ordinary claim. The algorithm never has to find c.

Another proof of the last-return step is useful in [Lean](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/20ff05229ccc33672d0edafc8f2a74eda2cc7815/formal/FrontierResearch/ProofDescent.lean#L45). If T has a different root, it is already known to have index below k, using zero for non-Z roots. Whenever a projected counterpart would use index k, that visit is equal to the starting class under ≈_c. Replace the counterpart with the original T at the same visit. Thus at every step we can carry a term in S_k forward to the next position. This contradicts the endpoint. The finite descriptions, cost and replay proof of the paper now apply unchanged.

## A concrete constant test

Use the numerical M,D tests of the length paper with D≥1 and its stated M conditions. Replace its literal D tail by a tail containing (y^{D+1}x) y whose **every Y record** is (D+2,0). Other tails need only obey the numerical maxima and avoid the two forbidden pairs. This implies the maximality used above and includes the earlier D tails.

At i>1 on F_i the selected tail is a nonstack whose sole literal constant is F_{i+D}, by the shift calculation. At i=1 the displayed occurrence still gives σF_{1+D} and is retained. The tail is a nonstack on every assignment of two stacks, since that occurrence is one. Thus the spine and first cutoff arguments are unchanged. At t≥4 choose right, strip prefixes and follow left to the sole constant. At t=3 the right child is A(K(i,i−1),v) for the selected value v, with left path leading first to stripped v. In both cases every subsequent rigid term until F_{i+D} has the required high run when starting at an exception. Below the band only accessibility is needed. The short-part induction and E argument are unchanged. Thus every hypothesis of the conditional lemma holds.

For example put B=(y (y x)) y and d=3. Both x B and x (B x) satisfy the new test with D=1 and M=0. In the latter the outer J has gap 3k+2, but left child z. The argument tolerates this possible return without having to refute it directly. To justify left descent, strip initial prefixes and take the operator of J or the parameter of a unary symbol at each proper step. This reaches a literal constant by strict descent through subterms. For i>1 the Y restriction leaves only F_{i+D} as a possible endpoint.

The other records of the chosen tail remain restricted in the K argument. This does not settle [Q005](../research/questions/Q005.md).
