# A bounded number of questions at an unbounded boundary

14 December 2026 · [A327](../research/approaches/A327.md) · [issue 439](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/439) · ordinary proof · [article](../output/pdf/retention.pdf) · [scope](../research/claims/C144.md)

## The statement and its quantifiers

Fix a letter

    P x y = x (y x x V₃ … V_d),  d≥3.

The V are application trees on x,y containing neither x x nor y y as a subtree. Write y⁰x=x and y^{u+1}x=y (y^u x). Suppose some tail contains (y^u x) y with u≥2. For **each** such fixed P, full untyped βη conversion on all pairs of closed application trees over P is decidable. The decision obtained here may depend on two unspecified natural numbers for that P. The argument does not give a procedure that computes them from P.

In particular the two positive growth rates can coincide. The [uniform question at a tie](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) remains distinct. This rules out every such fixed letter as a witness for [Q005](../research/questions/Q005.md), but other non-erasing letters are outside this result.

Use the notation and section numbers of the [23-page length paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/fe1539aa4405fe7c7e1d8f8b31512c0a38d83f8c/output/pdf/length.pdf). Fix R as the largest u−1 from a displayed occurrence, so R≥1. In general R≤D with possible strict inequality. Sections 2–3 use these occurrences only to ensure a nonstack third argument if d=3 and the required nonstack somewhere in every list. Indeed the chosen subtree gives a nonstack on every stack pair, including at (0,0), and enclosing products retain it. Thus the products are total, each rigid name opens to J, and the finite congruence of the equations on values is exact for full conversion. In particular we use the [weak transfer](../research/claims/C121.md) with its actual head and arity hypotheses.

## 1. A bounded list of questions

Take b≥h+2, where h is the greatest tail height. Let S_b be the set of all finite values whose literal K(i,j) have i,j≤b. Do not bound stack indices, prefixes or unary indices. Membership is computable. Every active unary rule on an S_b parameter stays in S_b. By page 4 every K rule on the allowed constants stays inside except possibly

    F_i with b−D<i≤b,      E_j with b−M<j≤b.

Here M,D are the original numerical maxima from all tail records, used only as upper bounds. Choose b also above both maxima. Call the listed constants marked. Their number m=D+M is independent of b. Every unmarked rigid value of S_b has an exposed J with both children in S_b, allowing zero opening steps at a literal J.

Let ≈ denote full finite congruence on values. Ask the following m+m² yes or no questions at b.

* For each marked z, is there a rigid r and value v in S_b with z≈J(r,v)?
* For each ordered pair of marks z,z′, is z≈z′?

These are semidecidable uniformly in b. Enumerate terms and finite equality proofs. Count each question only once, even if it has many witnesses. No assumption is made that any negative answer can be certified.

Let n(b) be the number of yes answers. There is a largest integer N taken infinitely often by n, since n has finite range. There exists B such that n(b)≤N for all b≥B. Both N and B may depend on P. Fix them once. Given two inputs, evaluate their values. Dovetail these searches at every b≥B above the height, M, D and both inputs' literal K indices. Stop as soon as one b has N distinct successes. When N=0 use the first such b without waiting. The search terminates since arbitrarily large b attain N. At the returned b all yes answers have been witnessed. This is an existence proof of an ordinary algorithm with two fixed natural constants. It uses no oracle on the input.

Choose c≥b large enough to include every K index in the finite witnesses and proofs just found. Write ≈_c for the congruence that keeps every unary rule and all K definitions through coordinate c. All larger K are inert. This congruence is contained in ≈. The parallel proof and root projections in Section 3 apply to either system.

## 2. Why these positive answers suffice

**Retention lemma.** If U≈V and there are u,v in S_b with U≈_c u and V≈_c v, then U≈_c V.

Take a common reduct W in the full system. Induct on its number of nodes, quantifying over all five terms U,V,u,v,W and their reductions. The crucial point is that the smaller representatives need not reduce to W, nor need either of the actual terms be small. At each step the induction uses a proper subterm of the same W.

A stack as W forces U and V to be that literal stack. An initial nonstack prefix forces a prefix on both, and on both representatives. Strip once, use the two restricted projections for the representatives and apply induction on the smaller full common reduct. Congruence restores the prefix. A literal K as W forces that literal on both sides, since no rule opens to a K at the root. All these cases allow zero steps.

The remaining cases are rigid. U,V,u,v are rigid and u≈v. If both representatives are marks, their witnessed pair equality gives u≈_c v. Transitivity finishes this case. Otherwise an unmarked representative is restricted-equivalent to a J with children in S_b. If the other is marked, it is fully equal to that J. Its first question was positive, so it too is restricted-equivalent to some J with children in S_b. If it is unmarked it already has such a presentation.

Each actual root is J or an active name in the restricted system. An inert K cannot be restricted-equivalent to an exposed J. The restricted exposed children of U,V are restricted-equivalent to children in S_b by projection against the two chosen J terms.

* If W has root J, the exposed children of U and V reduce in the full system to the respective children of W. For a name, any parameter steps before opening can be repeated after opening in each copy. Since both actual roots are active when needed, the openings on these two terms are the same in both systems. Apply induction twice and restore J and any root equations in the restricted congruence.
* If W retains a unary name, both actual roots have the same name. The actual parameters reduce to its parameter in W. In every unary rule the exposed left child is exactly the parameter. Hence the restricted left projections just proved give the two parameters representatives in S_b. Apply induction to the parameter of W and restore the common unary symbol. Opening W would not in general decrease the node count.

This proves retention. It gives ≈ iff ≈_c on S_b by taking the inputs as their own representatives. The chosen J witnesses need only supply small representatives under projection. We never use them as new rewrite rules and do not require any decrease following a choice of witness.

## 3. A decision with finitely many active constants

For the two inputs keep the finite set of active constants through c, together with all inert K literals in the right sides of their definitions. All unary indices are still permitted. The retained set is closed under projection and all its active rules. An inert K equals only itself by the common reduct property. Every nonstack over this set reaches an inert constant by child choices and prefix removal.

Indeed go left to a literal constant, opening unary roots to enter their parameters. Both the left input of J and a unary parameter must be rigid. Thus this initial descent through proper subterms must end in a K. If still active, continue as on page 7 to F₁, stopping at any inert constant. The positive second coordinate transitions decrease the sum. The three left transitions from F_i with i>1 reach K(i−1,i−2). From F_i, including i=1, the occurrence (y^{R+1}x) y gives σF_{i+R}. Follow any retained copy in the opening as on page 18. Repeat until the first index above c. No intermediate literal needs to be opened on an individual path. Thus breadth-first search for shortest distance to the inert constants terminates. Projection makes the distance invariant under ≈_c. Every unary rule has the parameter on the left, retains it on the right and introduces no K. Consequently the weight and left length arguments of Sections 5–6 hold in this system.

For the rest of the argument use ≈_c as the ambient relation. In the calculation of Lemma 7 a large Z rise at x=σᵏz, y=n₀ can arise only from (y^u x) y. Its index k+u−1 is at most k+R by definition, including u=0. All other bounds there are independent of D. Take k₀>h+4 above all Z indices in the inputs and the finitely many active K definitions, with d(k₀+1)−1>(d+1)h. Allow Z through k₀+R−1 and Q as on page 8. Mark the last R positive Z indices.

Appendix B now follows a copy of the chosen occurrence to Z_{k+R} for each k≥k₀. Its calculations use the exponent of that occurrence, the bound on unary rises and the earlier length argument. They require no maximality among the other Y records. The stronger statement about an upper bound on all K successors by i+R would be false in general and is not used. Apply Appendix C with a separate ceiling on the Z rules used by a finite ≈_c proof. The same projection and parameter recovery work because the inert K stay inert throughout. Thus a marked Z at the root matches only the same symbol, and the parameters must be equal.

The finite bases and frames of Section 7, with inert constants in place of marked constants, now decide ≈_c on the inputs. Its cost uses minimum common reduct size **in the retained system**. No guessed witness expansions enter that comparison. Retention and Section 3 give both implications for full untyped βη conversion.

## Limit

The two hard-coded integers suffice for existence of a decider per fixed P. An effective bound on the input b alone would not tell us how many answers to wait for. Uniformity at positive ties is still unproved. Where the hypotheses of [Theorem 13](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/fe1539aa4405fe7c7e1d8f8b31512c0a38d83f8c/output/pdf/length.pdf#page=20) hold, that theorem gives the stronger uniform conclusion. With no growing unary occurrence this argument need not give a path to an inert constant. A different target or comparison argument may be needed.
