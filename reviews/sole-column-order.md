# Mathematical review of the two orders

14 December 2026 · [issue 431](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/431) · [candidate](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/160cbe38048e61daa65494d4effe886a730665ef/notes/2026-12-14-sole-column-order.md) · [earlier article](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/529c7c950dfe19005fa040edf1453a55aedcdfe1/paper/length.tex)

**First verdict.** The independent reader found the successor bounds and two-stage separation consistent with the given syntax. The assessment was conditional on the prior product, projection, transfer and path arguments. The reader recommended keeping the result provisional until the cases and several details of the paths were explicit. No Lean or earlier review was used.

**Response.** The [revised note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e57d6989cc89e2167b2f103c0c73d71c72b39536/notes/2026-12-14-sole-column-order.md) and [Appendix E](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e57d6989cc89e2167b2f103c0c73d71c72b39536/output/pdf/length.pdf#page=20) give the following details.

1. With A=0>C+G−D, the original note also allowed its second case. That would incorrectly propose an E stage and a positive jump of size zero. Take L=0 first. The other two cases explicitly require L>0. The article already treated them this way.
2. With j=H start at K(i,H) immediately. If i=1 this is the endpoint. Otherwise numeric weight H is preserved while i decreases by one at each chosen successor. For j<H, i=H+1 and the spine first reaches K(j,H).
3. When L>0, either C or A is positive since G≤D. Under X a numerical subvalue greater than one requires a numerical application. Take a lowest such numerical application. A star propagates, so its children are leaves. Only x gives zero, and x x is excluded. Thus x y occurs.
4. A path inside a single opening to a selected literal has no intermediate constant root. The concatenation through several openings does have intermediate constants. Each of these has positive second index and first index at least two. It is never an assigned F or E.
5. The initial k now exceeds 2h+C+D+19 plus the greatest input index. Both cutoffs therefore include the inputs and the constants in the definition of F₁.
6. E_j is assigned within the pair for k=j−D+C. F_i is in the pair for k=i. The first root has all its successors in U_k. Every assigned root in earlier pairs has all its successors in T_k. This is the required preservation at the second stage.
7. The theorem uses the results of Sections 2–7 and Appendices B–C. Its ordinary proof supplies the changed constant hypotheses. It does not claim an independent derivation of those earlier results or a formal instantiation of the decision.

**Rereading.** The same reader checked the changes to the note and confirmed the disjoint cases, direct path when j=H, source of x y, intermediate positive constants, height and input bounds, both stage numbers and earlier-pair closure. They found no remaining substantive objection under the inherited product, projection, transfer and accessibility lemmas. The [independent article reading](sole-order-paper.md) covers the passage to the decision procedure.
