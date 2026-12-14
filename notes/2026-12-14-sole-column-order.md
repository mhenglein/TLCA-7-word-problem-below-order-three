# Two cutoffs for simultaneous growth

14 December 2026 · [A318](../research/approaches/A318.md) · mathematical argument for [issue 430](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/430)

## Statement

Use the notation and page numbers of [Counting back to a shared argument, 19-page edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/529c7c950dfe19005fa040edf1453a55aedcdfe1/output/pdf/length.pdf). Fix

    P x y = x (y x x V₃ … V_d),  d ≥ 3.

The V are arbitrary application trees on x,y avoiding both x x and y y. Use the numerical tests X=(0,1), Y=(1,0) on page 1, taking records from every subtree. Write D for the maximum of zero and max(p,q)−2 over Y. Suppose D≥1 and a tail contains (y^{D+1}x) y. It can have any other records. There is no test on M.

Use F_i=K(i,0), E_j=K(1,j) for j>0 as on page 4. Give a positive K(i,j), meaning j>0, weight w=max(i−1,j). Use this weight from [the earlier argument](2026-12-14-sole-hidden.md), with its F subscripts increased by one. Define

    C = max({0} ∪ {p−1          | (p,0) in X}),
    A = max({0} ∪ {max(p−2,q−1) | (p,q) in X, q>0}),
    G = max({−1} ∪ {max(p−3,q−2) | (p,q) in Y, q>0}),
    L = max(A, C+G−D).

**Claim using the preceding lemmas.** If L=0 or A≠C+G−D, full untyped βη conversion is decidable uniformly for all closed application trees over this P. The test A=C+G−D>0 is a limit of the present order. No negative conclusion about those letters follows.

## Literal successors

At F_i with i>1, and at E_j with j>0, all literal constants in the respective openings satisfy

| source | largest F index | upper bound on positive weight |
|---|---:|---:|
| F_i | i+D | i+G |
| E_j | j+C | j+A |

The first column is attained. The top right entry is attained too. The bottom right entry is attained whenever A>0. Indeed, a Y record shifts its positive coordinates by i−2 and an X record by j−1. The spine contributes K(i,i−1) at F_i and F_j at E_j. The selected subtree supplies F_{i+D}. Products keep literal constants even inside other applications. This proves the table including the contribution −1 to G. In particular G≤D. At F₁ all coordinates are at most max(1,h), where h is greatest tail height, and the selected subtree still gives F_{1+D}. Unary rules introduce no constants.

At a positive K(i,j) with i≥2, the spine supplies K(j,i−1), and only bottom pairs can record. The only other possibility is K(i−1,j), present when x y occurs. Neither increases w. If L>0, x y occurs. Indeed G≤D, so either C>0 or A>0. Such an X record needs a numerical answer greater than one. Choose a lowest numerical application in its calculation. Both children must be leaves, since every application returning a star forces a star in its parent. Only a zero operator gives a number. That operator is x under X, and the other leaf must be y because x x is forbidden.

Here is a path fact used below. From a positive literal of weight H one can reach E_H when L>0. For j<H we have i=H+1, so use the spine successor K(j,H). If j=H, start immediately at K(i,H). At K(a,H) with a>1 select a literal K(a−1,H) supplied by x y. Iterate until a=1. Every opening on the way has weight at most H and no F. To reach a chosen literal in an opening, select a child of J containing it, strip a prefix or enter a unary parameter on the left. After the first opening each such step descends in its syntax. An individual path from a constant to a literal of its opening has no intermediate constant root. Concatenating the paths does visit intermediate constants. These are all positive K with first index at least two, so none is an assigned F or E. This holds without a bound on unary symbols.

## The order

For a sufficiently large natural k put s=k+D−C, f=k+D−1 and p=s+L−1. For the decision take m to be the largest index in the two evaluated inputs, including zero as a candidate. Use every k≥2h+C+D+20+m. Both cutoffs then exceed m and the height bound on F₁. Let T_k bound F indices by f and positive weights by p, with no other restriction. Let U_k increase only f by one. Then

    T_k  ⊆  U_k  ⊆  T_{k+1}.

An F_i with i<k sends every occurrence into T_k. For i>1 use i+D≤f and i+G≤k−1+G≤p, and at i=1 use the height bound. An E_j with j<s also sends every occurrence into T_k since j+C≤f and j+A≤p. These facts hold at the next levels with the corresponding shifted bounds. Thus only two intervals of allowed constants need to be kept closed during a decision on T_k,

    F_k,…,F_{k+D−1},       E_s,…,E_{s+L−1}.

The second is empty for L=0. It suffices to prove each marked constant equals only itself among terms of T_k. We prove this as a separation statement for every large k and at most two stages per k.

1. If L=0, separate F_k in T_k. No E stage is needed. The opening reaches F_{k+D} and lies in T_{k+1}. No E_j in T_k can leave it. This also covers A=C+G−D=0.
2. If L>0 and A>C+G−D, let L=A. Assign F_k to T_k and E_s to U_k. From F_k select F_{k+D}. The whole opening lies in U_k since k+G≤s+L−1. From E_s select a positive literal of weight s+L and follow it to E_{s+L}. Every term on this path lies in T_{k+1}.
3. If L>0 and A<C+G−D, let L=C+G−D. Assign E_s to T_k and F_k to U_k. From E_s select F_{s+C}=F_{k+D}. The whole opening lies in U_k since s+A≤s+L−1. From F_k select a positive literal of weight k+G=s+L and follow it to E_{s+L}. Every term on this path lies in T_{k+1}.

In cases 2 and 3 use ranks 2k at T_k and 2k+1 at U_k. F_i belongs to the pair for k=i and E_j to the pair for k=j−D+C, whenever that k is in range. The order within a pair is the one just specified. Thus the endpoint F_{k+D} belongs to a later pair, with first parameter k+D. The endpoint E_{s+L} belongs to the later pair with parameter k+L. In case 1 use rank k at T_k, omitting the U stages throughout. Assign zero to every root without a stage. If needed to obtain a sequence on all natural numbers, take empty sets below the first stage. When both stages are used, the first root in each pair opens entirely inside U_k. Thus it is safe to open while separating the second root in U_k. In case 2 the bound on positive weights in the first opening is k+G≤p, and in case 3 it is s+A≤p. The largest F in both openings has index f+1. All assignments in earlier pairs are to F_i with i<k or E_j with j<s and meet even the two bounds of T_k. The proofs run in reverse order. In every case the chosen endpoint is assigned a later stage and is absent from the current set. It can have a smaller stage number than some other allowed root. Only absence of its own label matters.

## Proof of separation

Index the stages by increasing k, with T_k before U_k when used. Keep the notation even for stages above a bound c. Omit the rules of assigned roots at stages above c. Keep all other rules. As on pages 3 and 16, common reducts give projection at active roots and inert roots match only themselves. The parallel proof is unchanged by omitting any collection of rules. Descend from c. At an inert stage the separation assertion is immediate.

Consider an active stage with set S and assigned constant z. Use the path just specified. It starts at z and all proper intermediate roots are unassigned. Each visited term lies in the set of the immediately following stage, hence in every later set. This includes all copies outside the chosen path while they occur in that term. Before the endpoint no match in S can have a later assigned root, by separation at that later stage. At the endpoint separation there forbids every match in S, since this particular endpoint is absent from S.

Suppose z equals a different term t in S. Carry a matching term in S along the path, starting with t. If the matching term is z, replace it by t at that position using transitivity. A later assigned root is impossible there. All earlier or unassigned rules on a matching term in S preserve S by the table and the bound for the first stage when S=U_k. A child choice or prefix removal therefore gives another match inside S. Each iteration consumes one edge of a fixed finite path. This contradicts the endpoint. Descending induction proves separation.

Every finite proof uses only finitely many assigned rules, so it survives at some c. Thus the separation holds in full congruence. The marked roots in T_k all have stages at or above the stage for T_k. Their sets contain T_k. This proves the required statement.

## Decision and scope

With the above choice of k the evaluated inputs are in T_k. Every nonstack over T_k reaches a marked constant. Follow left to F₁ as on page 7, stopping at any earlier mark. Now follow retained occurrences from F_i to F_{i+D}. This includes i=1 and stops in the first marked interval. Before stopping, the closure just proved applies to each move. Hence the shortest distance to a marked constant and the left length calculations on pages 7–8 apply with this new set. No run alignment is required.

Separately choose k₀>h+4 above the Z indices of both input values and all allowed unmarked constant definitions, with d(k₀+1)−1>(d+1)h. Bound Z indices at n=k₀+D−1 and Q indices as on page 8. Lemma 7 on page 9 bounds unary rises using every record. Appendices B–C need only the indicated occurrence and the established constant properties. The procedure of Section 7 therefore decides equality, using [the transfer](../research/claims/C121.md). Neither proof ceiling is part of the algorithm. This concerns only the displayed syntax. The question about arbitrary [single letters](../research/questions/Q005.md) stays open.

**Limit of the order.** If A=C+G−D>0, both first openings may introduce positive weight p+1 and F index f+1. Neither is then inside U_k. Reversing which coordinate is enlarged first has the same problem. This is a failure of these intermediate sets. It gives no information about whether an intermediate match to the other constant is possible. The selection of a single surviving copy and the two types of cut avoid any assumption about the sizes of finite equality proofs.
