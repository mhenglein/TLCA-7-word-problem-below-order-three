# Checking the discount on literal squares

13 December 2026 · [issue 274](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/274) · [A161](../research/approaches/A161.md) · [submitted proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/62bc53760b5753e1a89bdc55fd45bb5a1d451bc7/notes/2026-12-13-sole-square-weight.md)

## Independent mathematical reading

The reader accepted the two rejection tests, bare and non-bare cases, the long advance and all three ranges of the forced step, assuming Sections 2–4 of [the paper](../paper/sole.tex). In particular the apparent dependence of r(a^m t) on m disappears as soon as the outer operator a is non-bare. Then r(a^m t)=r(a)+1. With a=P each prefix does add one. Thus the estimate at a call and the estimate after a forced step use different rank calculations.

The reader raised two wording concerns. First, reject mismatched classes on whole calls, never on their states before alignment. Both notes now spell this out. For instance R P and R F(P) agree by one step even though P is bare and F(P) partial. Second, the reader suspected that the square proof had used the formula for a final leaf. The integrator checked [line 19 of the square submission](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/62bc53760b5753e1a89bdc55fd45bb5a1d451bc7/notes/2026-12-13-sole-square-weight.md#L19), which already says w S^m(D(w)). The alternatives S^m(P) or S^m(w) are correct in [the separate leaf argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5f24f7bdbe0ec95444165808fb0ff7c0c724f789/notes/2026-12-13-sole-weight.md#L19) only. The rank test now repeats the square formula. Neither clarification changes the algorithm.

## Integration checks

The integrator checked that the exclusion arguments use only the first split before a recursive request. They do not assume the comparison terminates. At common rank above two a non-bare ending has possible ranks q and q+1 before the split. A literal square at rank d above two has possible ending ranks d−1 and d. At a call the advanced ending starts at d+m. At a forced step with parent rank k it starts at k−1. The second pair of intervals is disjoint when d≥k+2. At d=k+1 the intervals can meet, so the charge on a square cannot be dropped by this test.

The extra arithmetic controls used m in {1,2,3,4,7,15,31,64,128,1000}, k from 3 to 50 and d from 2 to 50. The integrator compared the two bounds for D(a) and B(a,P) with W(k), the displayed increase in the non-bare case with the sum of the old charges for each permitted square flag, and the accumulated advance with 4W(d). All were strict. These finite checks supplement the inequalities in the proof.

An additional local falsification test enumerated the 626 ordered trees on one through eight leaves. For each m in {1,2,4}, a direct implementation of the comparison accepted both orders of all 1,078 single weak contractions, enumerated at every subtree. It rejected the calls on S(R) and R P, and the answers on the 65 trees of up to six leaves were symmetric and transitive. These were scratch controls. The ordinary proof is independent of this finite enumeration and no new Lean theorem is claimed.
