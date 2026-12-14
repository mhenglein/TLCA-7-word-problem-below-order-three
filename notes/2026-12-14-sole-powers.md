# Arbitrary inner powers in the moving requests

14 December 2026 · [A281](../research/approaches/A281.md) · ordinary argument

Write x⁰y=y and xᵐ⁺¹y=x (xᵐy). Take d≥3. Use arbitrary choices at each position from

    x,       y,       T=(y x) y,       U_m=(y (xᵐy)) y     (m≥1).

All symbols here denote trees in x,y. Fix the one binary letter P x y=x (y x x V₃ … V_d).

**Claim.** There is a uniform decision for full βη conversion on two finite nonempty closed application trees over P.

Use the growing request construction and notation in [the paper](../paper/requests.tex), especially Appendices A–F. Its first two decisions cover the case with no U_m or with largest exponent one. Assume that the largest exponent is M≥2. Two changes are essential.

* Several constants near the bound can leave the finite set. Take a jump of maximum length. Before that jump reaches its new constant, a shift along the left spine distinguishes every intermediate root from the possible exits.
* At zero a change can now add a star rather than a zero. An unbounded sequence of stars may agree with the ultimate behavior at F₁. At each position read a bounded distance down the right path as well. Even for d=3 a prefix and a rigid argument behave differently.

## 1. Products and the constants

Use the same finite values, Q₀=Z₀, Qⱼ=Yⱼ for j>0, and rules (1)–(2) with the new body A. In this note powers on values use the product at each application.

The induction in Appendix A applies to every exponent. For two nonstacks the only new bottom pair in xᵐy uses both variables. With a left stack of positive index j and a nonstack b, each product in n_{j−1}ᵐ b is available by the preceding stage for arbitrary nonstacks. The resulting value is a nonstack. Multiplying by b on the left and then on the right uses only nonstacks. In the reverse order the inner a · nⱼ uses one fewer prefix than (σa) · nⱼ. All additional applications of a then use two nonstacks. A rigid result w gives nⱼ · w = σHⱼ(w), so the final product of U_m uses Qⱼ. The zero and rigid base clauses are unchanged. In both mixed orders no new K occurs and all existing K in the nonstack survive, exactly as in Lemma 8.

**Failure of the previous invariant.** A layer A(n_t,v) for rigid v now includes

    U_m(n_t,v) = J(J(v,n_tᵐv),v).

When m≥2 even n₁²v uses n₁ · (σH₁(v)). Its body starts with (σH₁(v)) · n₀ = Q₀(H₁(v)). H₂ can therefore create a request inside a parameter. The argument on page 13 for contexts consisting solely of constructors between successive changes no longer applies.

**Lower indices suffice.** On a formal rigid argument v, the context Hⱼ(v) introduces only J, nonstack prefixes, stacks and Q_l with l<j. To check this prove simultaneously that n_t applied to either a rigid input or a single prefix on it introduces only those constructors and Q_l with l<t. At t=0 it adds only a prefix. At t>0 the first spine product of the body is J with a stack, or Q_{t−1}. For each U_m, iterate n_{t−1} on the input. If t−1 is positive every output has a single prefix on a rigid term, and if t−1 is zero every step just adds a prefix. The two further products in U_m use two nonstacks. After the first spine product the accumulating operator is rigid. The final application of n_{t−1} has rigid right operand. This proves the induction. There is no positive-subscript Z among the introduced names.

For K(i,j) the table in Appendix B has exactly the following changes in its U column.

| i | j | From U_m |
| --- | --- | --- |
| i>1 | j>0 | K(i−1,j) |
| i=1 | j>0 | K(j,j+m) |
| i>1 | j=0 | F_{i−1} |
| i=1 | j=0 | F_{m+1} |

Indeed for i>1 the first application of n_{i−1} to nⱼ gives σK(i−1,j). All subsequent applications of n_{i−1} and the remaining products retain this sole constant. At i=1 the inner power gives n_{j+m}. A positive j then gives Qⱼ(K(j,j+m)), and zero gives σF_{m+1}. Thus the U_m results are all nonstacks. Each displayed reference is present in the rule. As before a nonstack at the third position gives J in the zero column, and a leaf there implies a later position exists.

All definitions are still finite and have root J. The exact value and confluence arguments in Appendices A and B apply. The new names in H do not affect the arguments. Products never inspect the inside of a rigid input. In particular the value criterion is an equivalence for full conversion by [C121](../research/claims/C121.md), and common reducts still characterize the congruence with any specified K rule omitted.

## 2. Several exceptional constants

The original observations record the stack index of the right child, or a star otherwise, then move to the rigid left child. In each complete block W_t (called U_t in the paper), the U_m positions give stars. At F₁ the block repeats with period d−2, with zero for each leaf from position d down to 4, stars for T and U_m, and a star at the end. The short parts still end in a star. The extra Q inside H do not occur on its left spine, since U_m(n_t,v) is a right argument. Every sequence from a fixed rigid term therefore still reaches F₁ by the left spine calculation in Appendix B.

Take b≥M+8 larger than every input index. Allow all K(i,j), j>0 with max(i−1,j)≤b and all Fᵢ, i≤b, as on page 10. Keep closed the M constants

    E_s = K(1,s),       b−M<s≤b.

Each other allowed rule uses only allowed K. For i=1 at positive j≤b−M use j+m≤b. At i=1 in the zero column use m+1≤b. The other rows do not increase the bound.

**Alignment.** In E_r with b−M<r≤b, a run W₀ … W_{q−2}, q≥8, must start at a literal marker on the left spine of first index ≥q. Use the proof on page 11. Its dth entry is zero with d(q−2) consecutive places free of zero after it. It must end a true W₀. An earlier zero of a W₀ would repeat. A zero in a short part is followed by another in fewer than 3d places, unless the next marker is K(1,1) or F₁, from which the large final entry is impossible. A shorter aligned marker of first index i≥2 but i<q would show a star or the start of a new W₀ at position di−1 instead of i−1.

The first marker of large first index in E_r is F_r at offset d−1. No first index on its spine exceeds r. Consequently the exits are pairwise inequivalent by comparing their runs at that offset.

**Avoidance without a last visit.** At E_s choose a position of U_M. Its path through the initial definition takes k left choices, 0≤k≤d−3, then a right choice to Q_s(K(s,s+M)), then L to K(s,s+M). At any positive number h≤k of the initial left choices the run for first index s at F_s now starts at offset d−1−h. Indeed E_r starts with its d−1 short entries. Each of their proper positive suffix offsets is still inside that same short part, not the start of any constant. Since s≥9, alignment with q=s excludes the earlier run in every E_r. This excludes all intermediate terms before the right choice.

From that right choice onward every visited rigid term has an observation run W₀ … W_{b−1}. Descend from K(s,s+M) by the first row, holding the second coordinate fixed and decreasing the first by one at each step, until reaching E_{s+M}. Repeat maximum jumps and descents. At each descent both possible heads have a coordinate >b. At any later jump every possible head has first index >b. To reach a displayed occurrence take child choices, using L for a parameter and stripping prefixes. Each intermediate rigid subtree has a literal K at its head, found by descending left or taking parameters. A coordinate >b supplies the required run at that head or the next marker. A nonstack prefix already distinguishes a term from every exit.

Thus every positive address on the chosen walk avoids equality to all exits. A finite proof equating an allowed term t with E_s omits the rule of some later external K on the walk. Project the address as in Lemma 10 with that rule withheld. Only the literal target can reduce to that atom. From t reaching this target requires opening an exit. At a positive address that contradicts avoidance and at the empty address t itself is an exit, necessarily E_s. Hence comparison can reject each exit against every different allowed term.

## 3. The changes and the comparison

Put J_r⁰(v)=v and J_rᵐ⁺¹(v)=J(r,J_rᵐ(v)). At Qⱼ(r) the changes in Appendix D become

    D_{j,T}(r) = Hⱼ(r),          D_{j,m}(r) = Hⱼ(J_rᵐ(nⱼ)).

The displayed request paths are again R L^{d−t} R for every T or U_m at position t. Each goes to Qⱼ of the indicated change. Every other newly introduced Q, including inside a change, has strictly smaller index by section 1. This includes the terms from A(u,r) with u=Hⱼ(r), since that calculation uses only two nonstacks. For k>0 in a Zₖ rule, a=σᵏr gives a · n₀=Z_{k−1}(r). Each further application of a adds no name. Thus U_m supplies Q₀ of a constructor expression in r and Z_{k−1}(r). The finite initial set S of Appendix E still works with all exits left closed. In particular there are no positive-subscript Z in a change outside its argument.

**Index test.** Equality of Qⱼ(r) and Q_l(s) forces r≈s by L. At the position of U_M the two changes must also be equal by projection then L. In their left observations the change at j prepends W₀ … W_{j−1} followed by a star, since M≥2. Counting positive entries distinguishes any two different indices except zero and one. In that last case the same infinite sequence, beginning with a star then the observations of r, would equal itself with W₀ prepended. The tail would have periods d and d−2, hence two. W₀ has two adjacent zeros and a star. This is impossible. Equal parameters at equal indices suffice by congruence.

**One additional measurement.** At a rigid root follow right choices for at most L=max(3,M) steps. At the first nonrigid value record the distance and whether it is a prefix or a stack, recording the index for a stack. If the first L steps all yield rigid values, record that fact. Repeat down the left spine from the original root. Each entry refines the earlier index or star and is invariant under equality.

Apply the decision on page 12. Use the new observation for the first n entries at comparison depth n. These finite tests may open any rule. All actual recursive calls keep to the allowed constants, rejecting each exit against a different term. Compare Q roots by the new index test. The remaining constructor, equality and repetition rules are unchanged. The proof of correctness in case of termination is identical. It uses the full system when measuring the least common reduct of equal inputs.

## 4. Finite contexts at several indices

A fixed finite term can contain requests of many indices. A change at j can even contain lower requests that themselves generate long changes. We need a replacement for Lemma 12.

For a rigid input z, consider finite contexts made from z, J, prefixes, stacks and requests Q_i up to a given index. There are no K or positive-subscript Z outside z. Substitution duplicates the same z at every hole. Composition C D means C[D[z]]. Write D_j* for any finite composition of changes at index j, omitting identity changes.

**Lemma.** Starting at any one of a finite list of such contexts over z, stop on reaching z. During a descent, all visited terms before the stop are described by a finite union of patterns

    C₀ D_{j₁}* C₁ D_{j₂}* … D_{j_h}* C_h [z],       j₁<…<j_h,

with fixed constructor or request contexts C_i. A constant stack is also possible. On an infinite descent before the stop, the side eventually follows only displayed request paths at one fixed index.

**Proof.** A descent may choose a child after exposing J, take the parameter of a request or strip a prefix. Do not descend any further at a stack. Induct first on the upper bound on request indices in the starting context, then on its size. With no requests all steps are proper descents. For a constructor the same result follows on its immediate subcontexts by the size induction. A hole ends the descent.

At Qⱼ(B[z]) keep r=B[z] intact initially. A succession of displayed paths leads to requests Qⱼ(w(r)), with w in D_j*. Intermediate points on these paths have the form C[w(r)] for finitely many subcontexts C of the rule. If these paths continue forever the infinite assertion holds. Otherwise the step leaving them leads to the current parameter or to one of finitely many other subcontexts over that parameter. The latter have indices strictly below j. Indeed all newly occurring requests of index j were at the displayed positions. Apply the lower-index induction until the parameter is reached. Any patterns so obtained may have the block D_j* B appended on the inside, preserving strict increase of indices.

When entering w(r), peel off its first change if there is one. This change is itself a fixed context with indices below j. Use the lower-index induction again, with the remaining suffix as input. Any pattern so obtained ends with the same kind of block D_j* B. Formally, once the displayed segment ends, fix its finite word w. On entering w(r) use a subsidiary induction on the number N of changes still around r. At N>0 a descent in the outer change either stays there forever, in which case the lower-index assertion applies, or reaches one copy of the suffix, with N−1 changes. Keep that suffix opaque until it is reached. One branch enters just one copy and never returns to a sibling. This is why duplication cannot reset N. Before this entry the lower-index patterns have only the unentered suffix followed by B on their inside. Thus the same finite list of patterns suffices for every N. At N=0 use the size induction for the proper subcontext B of the starting request. This adds a finite union rather than another simultaneous block. The case j=0 uses the constructor case for the lower bound. This proves both assertions. ∎

Apply the lemma after a side leaves S. This happens only by opening a request Qⱼ(r₀) from S. Use that request with r₀ as the hole. Stop at the first visit to any member of S after leaving, including any subterm of r₀, since S is closed under subterms. Cutting a descent short only removes cases from the lemma. If the path reaches a stack the branch stops. Every rigid context in this proof has a fixed number of left steps to its input. In its formal syntax a rigid leaf can only be the hole. Each J passes left and each Q passes to its parameter. No claim about every copy is needed.

## 5. No fixed term recurs on an infinite branch

If one side repeats a fixed term infinitely often, the other terms at these visits are all distinct. They cannot be in S infinitely often. Choose one pattern and fixed starting input occurring on an infinite subsequence. At least one block of changes must be unbounded. Starting from the outside, fix each bounded block by passage to a subsequence until reaching the first unbounded one. Require its length to tend to infinity. Strip any initial prefixes. All preceding contexts together expose the input to this first growing block at a fixed left offset, by section 4. Thus the observations of a fixed rigid term would match those from arbitrarily long compositions at that index j to increasing lengths.

Select nested infinite subsequences fixing successive changes from the outside. The ordinary observations of the fixed term must coincide with those forced by this infinite sequence of changes. The extra measurement also agrees wherever it is forced by the corresponding finite prefix of changes. Every change contributes at least one left position after removing identities.

For j>1 infinitely many positive observations are forced by the complete blocks. This contradicts the eventual F₁ block. For j=0 or 1 compare the following features.

* None of the forced left positions has a prefixed immediate right child. Indeed at the complete layer W₀ each right child is n₀, a rigid input or a rigid T or U_m result. For J_rᵐ(nⱼ) the immediate right child is a stack or rigid.
* If any T or U_m occurs at position four or later, the F₁ block has an immediate prefixed right child, namely σF₁ or σF_{m+1}. This contradicts the preceding observation.
* Otherwise the only nonleaf is V₃=U_M. At j=0 each change contributes one star. For d>3 the F₁ block contains a zero. For d=3 its three right choices instead lead to a prefix. Explicitly F₁ has right child A(F₁,σF_{M+1}). The final U_M in this body is a J whose right child is σF_{M+1}, since its two arguments are nonstacks. In contrast the right path of J_rᴹ(n₀) reaches a stack at distance M, with only rigid terms before that. The bounded measurement distinguishes them.
* Still with V₃=U_M only, at j=1 each change contributes W₀ then a star. The extra star comes from J_rᴹ(n₁), with a right path ending at a positive stack at distance M. This never occurs at a position in the eventual F₁ block. Its ordinary leaf positions lead immediately to n₀. At its remaining position take R to A(F₁,σF_{M+1}). For d=3 the next two steps reach a prefix as above. For d>3 the next right child is either σF_{M+1} or F₁. From F₁ the next right child is n₀. In particular the stronger observation is needed even when the ordinary star patterns agree.

This exhausts the possibilities. In particular each side eventually stays outside S on an infinite branch.

## 6. The two moving sides

Suppose there is an infinite branch. Discard an initial segment so both sides avoid S. By section 4 each eventually follows consecutive displayed paths at a fixed index. In a simultaneous comparison of Q roots the algorithm stops or compares parameters. This last step cannot be on a suffix consisting of consecutive displayed paths. In particular it is not necessary that the parameter be free of smaller requests. They were dealt with in the induction in section 4.

After a start on just one side the common R must finish the other path, leaving the states start and R. Another R is required, so only R R can then occur. Inducting as on page 14, the states exchange forever. The last argument is T or some U_m. In each comparison of a request Qⱼ(r) with the right child of another request Q_l(s), examine the observations after R,L. This amounts to ignoring the first entry of the next comparison on the R children. Put u=Hⱼ(r). On the first side we reach

    J(u,A(u,r)) b₃ … b_{d−1}

with all applications by J. On the other side we reach the changed parameter.

* If j,l>0 the ordinary observation at d−1 still gives star and zero. Every final T or U_m supplies a star at the start of W₀.
* If an index is zero, choose the order at a recurring position so l=0. A final T leaves the zero request fixed, contrary to section 5. A final U₁ gives the previous contradiction at position d−2. The first side has a star from A(u,r) but the other has a growing initial string of zeros.
* Suppose l=0 and the final tail is U_m with m≥2. The zero change wraps the parameter s in J_sᵐ(n₀), so after many returns each fixed initial left position has a right path reaching n₀ in exactly m steps. When j>0 the first side has two consecutive zeros from W₀ in u after the d−2 earlier entries. This disagrees already with the ordinary stars of the zero changes.
* For j=l=0 use the refined observation at d−2. On the first side that position is J(r,A(r,r)). After three right choices it reaches r. Indeed the first gives A(r,r), the second the last argument J(J(r,J_rᵐ(r)),r) and the third r. By now r itself has been changed by the same final U_m, so it has m right choices to n₀. The first m right choices from J(r,A(r,r)) are therefore all rigid. On the second side the mth choice hits n₀. This includes m=2 and d=3.

Each contradiction is at a fixed position and is eventually detected by the depth test. Thus every branch ends. Finite branching proves termination. Together with the exact value criterion and the exception test this establishes the claim. ∎

## 7. Scope

This proof uses that all newly introduced requests not at the displayed positions have **lower index**. A different way of building the inner argument could put a request of the same index inside its own changed parameter. The comparison also needs the left observations, the bounded right measurement and the special paths to the exceptional constants. The argument is ordinary mathematics. Neither the formal conversion criterion nor the ground address lemma certifies this algorithm. It gives no conclusion for the [general one-letter problem](../research/questions/Q005.md).
