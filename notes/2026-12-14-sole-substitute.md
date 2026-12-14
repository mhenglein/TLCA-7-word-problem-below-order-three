# A moving request at index zero

14 December 2026 · [A275](../research/approaches/A275.md) · ordinary argument

**Claim.** Let T=(y x) y and U=(y (x y)) y. Take d≥3. Choose V₃,…,V_d arbitrarily from x,y,T,U. Fix the one letter

    P x y = x A(x,y),       A(x,y) = y x x V₃ … V_d.

Full untyped βη conversion on finite nonempty closed application trees over P is decidable uniformly in the list.

Assume some U occurs, since [C130](../research/claims/C130.md) handles the remaining case. Two changes break its proof. A request with right stack zero can change its own parameter. Also the constants obtained by multiplying two stacks can now refer to constants with unbounded indices, through requests of increasing nesting.

We use an upper limit on the constants, with one exceptional constant whose equation need never be used. To deal with changing parameters, at comparison depth n inspect the first n observations on just the left spine. If the same term returns infinitely often, the other side cannot keep growing in a fixed context. This argument permits a computation to restart with any of finitely many parameters, even when growth between restarts has no given bound.

## 1. The equations

Use the sorts, product, representatives and rules (1)–(2) on pages 2–3 of [A growing argument](../output/pdf/requests.pdf). All uses of A take the new list. In particular nᵢ are stacks, σ increments stacks and prefixes nonstacks. J(r,b) applies a rigid operator r to a value b. K(i,j) with i>0 stands for the rigid part of nᵢ · nⱼ. Write

    Q₀(r)=Z₀(r),        Qⱼ(r)=Yⱼ(r) if j>0.

Thus (σr) · nⱼ = Qⱼ(r) when r is rigid. For k>0, (σᵏ⁺¹r) · n₀ = Zₖ(r). The rest of the product is unchanged. The only new body calculation is

    U(x,y) = (y · (x · y)) · y.

**Totality.** The induction on two nonstacks still works. Each bottom pair in A uses one leaf of each variable. For (σa) · b the predecessor a replaces x, so every product in A(a,b) has smaller prefix sum. Every nonleaf is rigid and introduces no name.

As before, induct on j for both mixed orders. First take nⱼ · b for all nonstacks b. At zero use σb. For j>0 take x=n_{j−1} and y=b. The first spine product b · n_{j−1} is rigid by the preceding stage. For U the preceding stage also gives n_{j−1} · b, a nonstack. The remaining two products for U use only nonstacks. T just applies the first spine product to b. The spine stays rigid, and n_{j−1} acting on the result gives a single prefix on a rigid term.

Next compute a nonstack applied to nⱼ, **inducting also on its prefix count**. A rigid operator uses J and the exceptional cases are named. Otherwise j>0 and the operator is σa. In A(a,nⱼ) the first product is σu with u rigid, so the second product with a is rigid. A T gives Qⱼ(u). For U the inner a · nⱼ is rigid by the shorter prefix count. Acting on this with nⱼ gives a single prefix, and the last product of U uses Qⱼ. The final a acting on the rigid body uses two nonstacks. At j=0 the two mixed orders use σb for n₀ · b, and either J or a named Z in the opposite order. Section 4 specifies U inside those named rules.

**Preservation of constants.** Each mixed calculation preserves exactly the set of K constants of the nonstack. In the same induction, products of two nonstacks preserve the union by J and the use of both variables. The mixed base cases retain the rigid input. The first spine product retains this set in each recursive case. None of the remaining applications multiplies two stacks and none discards a rigid operand.

For rigid v write nⱼ · v=σHⱼ(v) even at j=0, with H₀(v)=v. The usual layers A(n_t,−) for t=j−1,…,0 use only J, stacks, prefixes and copies of their input. In fact U(n_t,v)=J(J(v,σH_t(v)),v), using an earlier H. This proves the assertion by induction.

The three definitions therefore still compute finite contexts. The K definition starts with a rigid body after three spine applications at the latest, as detailed below. All rules give J at the root. A third argument that is a leaf implies d≥4 because U occurs. The representative and product compatibility proofs of Lemma 3 of the paper use only these facts, the single-prefix identity for products with rigid right argument and substitution of rigid inputs. Thus they apply unchanged. In particular [C121](../research/claims/C121.md) supplies the exact conversion criterion and cancellation. The parallel proof of Lemma 4 gives common reducts for any subset of the rules, retaining each parameterized rule as a whole or omitting it completely. An omitted name becomes a constructor. An omitted K is an atom. Projection applies whenever both sides expose J. No termination of full expansion is assumed.

## 2. Which constants occur

Use Fᵢ=K(i,0) and Eⱼ=K(1,j) for j>0. Here F indices are **first indices**, as in the growing argument paper. The following are all the literal K references in one opening of K(i,j), without opening any of its descendants.

| Starting constant | First two applications | Possible further references |
| --- | --- | --- |
| i>1, j>0 | K(j,i−1) | K(i−1,j) |
| i=1, j>0 | K(j,0) | K(j,j+1) |
| i>1, j=0 | K(i,i−1) | Fᵢ from T and F_{i−1} from U |
| i=1, j=0 | F₁ | F₁ from T and F₂ from U |

For j>0 put v=K(j,i−1). In A(n_{i−1},nⱼ) the first two products give σv and Q_{i−1}(v). A T gives Qⱼ(v). In U, if i>1, the inner product is σK(i−1,j). The next mixed product preserves this sole K and returns one prefix. The final product uses Qⱼ. If i=1 the inner product is n_{j+1} so U gives Qⱼ(K(j,j+1)) directly.

For j=0 the first two products give nᵢ and σv with v=K(i,i−1). A T gives σFᵢ. A U gives Z₁(F_{i−1}) if i>1 and σF₂ otherwise. At position three a stack n_t gives Q_t(v) and a nonstack b gives J(v,A(v,b)). In either case the left child after exposure is v. Further arguments use J. Apply H_{i−1} in every row. Every stated U reference actually occurs, including one inside a third nonstack argument.

In particular from Eⱼ the U reference gives K(j,j+1), and the first row then gives K(j−1,j+1) and so on to E_{j+1}. The indices in unrestricted expansion are unbounded.

## 3. A single constant can be kept closed

Choose b≥8 larger than every input index after evaluating the words. Take as allowed constants all positive-column K(i,j) with max(i−1,j)≤b and all Fᵢ with i≤b. Call the allowed set less E_b the set M. Each definition in M uses only M together with E_b. The first row keeps both new coordinates at most b. In the second row j<b and hence j+1≤b. In the last two rows i≤b and 2≤b. The other rules introduce no new K.

**Observation.** Record the stack index of each right child or a star for a nonstack while descending left from a rigid term, exposing roots as necessary. Every sequence eventually follows F₁. Indeed J goes left, Q and Z return their parameters, and the table gives the exact next K on a left spine. For j>0 it is K(j,i−1) and for j=0 it is K(i,i−1). The positive steps decrease the sum. From Fᵢ with i>1 two positive steps after the zero step reduce the pair (i,i−1) to (i−1,i−2). At F₁ the block repeating forever has length d−2. It reads the positions from d to 4 with zero for each leaf and a star for T or U, and ends with a star.

Hⱼ(v) prepends blocks W₀,…,W_{j−1}, each of length d. The block W_t reads positions d down to 3 with t for x and stars otherwise, then t,t. At K(i,j) the observations start with W₀,…,W_{i−2}, then a short part of length d−1 for j>0 or d−2 for j=0, ending in a star. This follows from the computations in section 2.

**Alignment lemma.** For all d≥3 and all lists containing U, no run W₀ … W_{b−1} occurs in the observations from E_b. Here is a direct alignment check. The left spine from E_b passes through F_b, then K(b,b−1) and its decreasing positive chain, and eventually F₁. All first indices are ≤b. Even when d=3 the last block is defined and repeats the single star. The last zero of a proposed W₀ is followed by d(b−1) entries with no zero. A zero earlier inside an actual W₀ is therefore impossible. A zero in a short part has fewer than d positions left there. At the next marker with first index at least two a new W₀ ends within a further d entries. If the next marker has first index one and second index at least two, first pass another d−1 entries to a zero column with first index at least two. If the next marker is K(1,1) or F₁ no large numerical entries remain at all. Thus the proposed run starts at an actual block W₀ of a marker K(i,j), with 2≤i≤b. At position di−1 it would require i−1. Instead the positive short part ends in a star or the zero short part has ended and a new W₀ begins. Neither works.

**An escaping path.** Use addresses made up of L, R and a descent through a nonstack prefix. At a named rigid root expose J before choosing a child. Even at an unopened Q or Z this lets us reach its literal parameter by L. Thus one can walk to any literal K in a term using the syntactic path, replacing descents through parameters by L. A prefix is a separate constructor and cannot equal a rigid term.

Start at E_b. Follow the actual U reference to K(b,b+1). Then use the first row of the table to decrease the first index by one at a time, holding the second fixed. At E_{b+1} repeat the construction. Every K reached after the first jump has first index >b or second index >b. The same separation holds for the head of any rigid intermediate term during these descents and later jumps. Indeed each intermediate term is a literal subtree of the current definition. Its head is obtained by going left at J and taking the parameter of Q and Z until reaching a literal K. Both possible references during a descent have a coordinate >b. At a later jump even the zero column has first index >b.

A head with first index >b supplies the entire forbidden run of observations. If its second index is >b then its next left marker supplies the run. Thus no visited term from K(b,b+1) onward is equal to E_b. All possible visits up to equality are confined to the finite prefix strictly before K(b,b+1), including any intermediate J contexts there. Take the last term v on the path equal to E_b. The suffix after v reaches infinitely many distinct K and every subsequent child is inequivalent to E_b.

**Separation.** Suppose t using only allowed K is equal to E_b. Fix a finite proof of equality with v. Choose a K on the suffix outside the allowed set whose rule that proof omits. In the system omitting this one rule, that K is an irreducible constant. All larger-index rules other than this one may still be used. Every child along the address to the target has a match from t in that system. For an exposed J use projection as on page 4 of the growing argument paper. A missing opening because the opposing root is the omitted constant would contradict the common reduct property. For prefixes strip the matching constructor. At the end only the literal target can have this constant as reduct, since all other rigid openings produce J. Thus the matched address reaches exactly that K. In particular the choices also give equal terms under the full system.

To leave the allowed set from t this walk must open E_b, by closure. If this first happens after a positive number of child choices the matched child from v would equal E_b, impossible. At address zero t must itself be E_b since each opening gives J. This proves that E_b equals no other term using only allowed K. We use this conclusion at comparisons, without assuming that every equality proof stays inside the set.

## 4. The shape of a request

For a rigid parameter r define the two changes

    Dⱼ,T(r)=Hⱼ(r),            Dⱼ,U(r)=Hⱼ(J(r,nⱼ)).

For j≥0 put u=Hⱼ(r). Even at zero the rule for Qⱼ(r) is

    J(r, J(u,A(u,r)) b₃ … b_d),
    b_t = r, nⱼ, Qⱼ(Dⱼ,T(r)) or Qⱼ(Dⱼ,U(r)) for x,y,T,U.

Applications in the display use J. Indeed nⱼ · r = σu, and applying that to r uses two nonstacks. For U the inner r · nⱼ gives J(r,nⱼ). All remaining contexts outside these requests use just J, prefixes, stacks and copies of the parameter. The paths to new requests are precisely R L^{d−t} R at the T and U positions.

**Index test.** Equal requests have equal parameters by L. From each follow the address of one U and then L. This equates Dⱼ,U(r) and D_l,U(s). The former prepends W₀ … W_{j−1} followed by the single entry j to the observations of r. The number of positive entries so prepended strictly increases with j, including from zero to one. Every sequence from a fixed term has just finitely many positive entries. Subtracting the equal counts in r and s gives j=l. Conversely equal indices and equivalent parameters suffice.

**Remaining zero rules.** At Zₖ(r) with k>0 set a=σᵏr. In A(a,n₀) the first two applications give a · A(a,a). The T value is Zₖ(r) and the U value is Q₀(Z_{k−1}(r)), since a · n₀ = Z_{k−1}(r). All are appended by J. The successive layers A(σᵗr,−) for t=k−1,…,0 use two nonstacks, introducing no names. The final root is J with left child r.

## 5. An effective comparison

At a call of depth n, starting at zero, check the categories, stack indices and prefix counts. On two nonstacks strip their initial prefixes for this test. Compare the first n left observations of the two rigid parts, using the full equations even beyond E_b. Reject any disagreement by projection. This test only reads one spine. It never suffices on its own to accept a pair.

For the actual comparison keep the ordered pairs on the current branch.

1. Accept identical terms. Reject a repeated pair. Reject a pair involving E_b and a different term by separation.
2. Compare stacks literally. Require matching nonstack prefixes and continue with the predecessors. Reject different categories.
3. Compare two Q roots by the index test and recurse on the parameters at equal indices. For matching Zₖ with k>0 compare the parameters.
4. Otherwise expose J at both rigid roots. Compare both pairs of children, requiring both answers.

Except for the bounded tests the terms use only allowed K. Each rule is necessary and sufficient by projection, the index test and congruence. Repetition is a sound rejection as on page 7 of [the paper](../output/pdf/requests.pdf). On equal inputs the size of a smallest common finite reduct decreases with each actual recursive call. Before projecting, move any initial parameter steps past the opening by repeating them in all copies. For a pair of matching names the common reduct either retains the name or has the parameter reduct as left child.

## 6. A fixed term cannot recur

First collect a finite set of starting terms for the analysis. Include both inputs, every allowed K and the right sides of all their rules except E_b. Take all subterms. Close also under opening Zₖ at the root for k>0 and taking subterms. This adds only the original Zₖ(r) and Z_{k−1}(r) as possible positive-subscript Z roots beyond those already inside r, by section 4. Decreasing the subscript while keeping the same parameter gives a finite list. Do not open Q in this closure. Call this finite set S.

**Finite context lemma.** When leaving S a side must have opened a Q request, since all other operations keep that side in S. Starting from Qⱼ(r₀) in S, the only way to keep passing through new requests before returning to S is to follow the paths of section 4. The parameter r becomes a succession of the two D changes applied to r₀. Indeed the changes themselves contain no names outside the argument. Leaving the displayed paths can only lead through a finite constructor expression into r₀ or a stack, or stop. In particular a branch that avoids S forever from some time onward must eventually follow consecutive request paths.

More precisely, every term visited outside S has the form

    C[Dⱼ,a₁(… Dⱼ,a_m(r₀) …)],       a_i in {T,U},

where j, r₀ and the context C come from finite lists. Zero-index T changes may be erased because they are identities. A context here may use its input several times. Take the subterms of a request rule computed with a formal parameter, and the subterms of either change, for each of the finitely many starting indices. The hole still denotes the old parameter until the next request is reached. For instance when d=3 with U, the right child of Q₀(p) has a right child Q₀(J(p,n₀)). Its left spine reaches the old p. This is sufficient because each further return to the request updates p itself. Only on entering the new Q do we take the longer parameter J(p,n₀). After leaving a request path, descending inside a change peels off its outer layer and enters a subterm of its fixed context. Entering the original r₀ returns to S. These cover all transitions, including removal of an outer prefix. A context that does not use its input gives a fixed term.

Suppose one side of an infinite branch visits one fixed term infinitely often. The other side at those visits must give distinct terms, since an ordered repetition rejects. Pass to a subsequence with one context using its input and fixed j,r₀. The lengths m tend to infinity after dropping identities and taking a further subsequence. After stripping initial prefixes the context C reaches the changing input by a fixed number of left choices. Indeed C has no K of its own. At J pass to its rigid left operand, at Q to its rigid parameter. A stack cannot be a rigid leaf, so this descent ends only at the formal input. The fixed opponent's rigid part after the same number of left choices is one fixed term s. As the tested depths tend to infinity its observations must agree to unbounded initial lengths with those of the changing parameter.

This is impossible. For j=0 each nonidentity change prepends a zero, whereas the eventual F₁ block contains a star. For j>0 each change prepends W₀ … W_{j−1} with an optional j. The fixed sequence would have to be an infinite concatenation of such blocks. To see this, successively select an infinite subsequence agreeing on the first choice, then the second and so on. Each selected finite prefix agrees with the observations of s, since both the number of changes and the tested depth tend to infinity. For j>1 the concatenation has infinitely many positive entries. For j=1 there can only be finitely many extra ones. The eventual sequence then repeats W₀ of length d and also the F₁ block of length d−2. It would have period two, whereas W₀ contains adjacent zeros and also a star. Thus neither side can revisit S infinitely often.

## 7. Two changing sides

On an infinite branch discard an initial segment so both sides avoid S and follow consecutive request paths. Simultaneous starts are impossible. Under the Q rule the branch would either stop or compare the parameters. These are finite constructor terms over their original parameters in S. Each step on either side until returning to S takes a proper subterm or stops. No request can intervene before that return. This is a direct descent, independent of the earlier nesting measure. Thus each side follows words R Lⁿ R with identical directions on both sides. At a start on one side the other is inside a word. The forced R completes the other word, leaving the pair of states (R, start) in some order. The next R can only finish the word R R. Repeating this reasoning forces the last position to be T or U and all remaining steps to be right choices. Each request repeatedly faces the right child of an opened request. We compare observations after R then L. At the next call on the R children, their observations after the first are exactly those from the following L children. Thus any fixed position is eventually tested.

If both indices are positive, compare after R then L at the (d−1)st observation. From a request Qⱼ(r) we reach the spine J(u,A(u,r)) b₃ … b_{d−1}. Its first d−2 observations precede u. The next is a star because the last position is T or U and j>0. From the right child of an opened Q_l(s), the same two choices give D_l,a(s) for the final letter a. Its (d−1)st observation is zero, since l>0. The depth test eventually detects this.

Suppose an index is zero. A final T leaves the corresponding request unchanged after R R, contradicting section 6. A final U on that side changes s to J(s,n₀) at every return, so the initial run of zeros grows without bound. Look when the other side is at a request facing the right child of this zero request. After R then L that child gives J(s,n₀). On the other side the spine above has a star at position d−2 from A(u,r), also when j=0. Eventually the growing run has a zero there. This too fails the depth test, including at d=3.

There is no infinite branch. Each call has finitely many children, so the comparison terminates. The equivalence of section 1 now proves the claim. ∎

The algorithm uses an increasing observation depth as a rejection test. It assumes no fixed bound on the size of a conversion proof. It combines the alignment method of [C129](../research/claims/C129.md) with the paired comparison of [C130](../research/claims/C130.md). The argument is ordinary mathematics, including the separation step with parameterized rules. [C131](../research/claims/C131.md) concerns ground binary trees only. For a further extension try (y (x (x y))) y. Its first jump from E_b can reach K(b,b+2), so a single exception no longer closes the constants at the same bound. The [one-letter problem](../research/questions/Q005.md) remains open.
