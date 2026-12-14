# A finite answer to a circular product

14 December 2026 · [A237](../research/approaches/A237.md) · ordinary proof

**Theorem.** Fix the one binary letter P x y=x ((y x) y). On arbitrary closed P-trees full untyped βη conversion of their translations is decidable.

The [earlier product](2026-12-14-sole-copy-tail.md) asks for Y=(P r) P inside its own definition. In words, Y → r Y. Give this request a name and recognize r applied to that name as the name itself. There is a further case in which successive requests have *different* parameters. The argument below handles this by checking one explicit equation at each application. It never compares infinite unfoldings.

## What suffices

Write S₀=P, Sᵢ₊₁=P Sᵢ, and Pᵏu for k prefixes on u. Write ≡ for conversion. By [the fresh argument](2026-12-14-sole-fresh-count.md), now checked in [C121](../research/claims/C121.md) at D=2 with V₁=x and V₂=y, ≡ on these words is generated in application contexts by

    (P a) b → a ((b a) b).

Indeed every root step on a fresh final variable adds two arguments to the spine it heads. The length determines the number of prefixes to restore at a common weak reduct. This discharges the fresh test of [C019](../research/claims/C019.md). This argument works with both variables repeated.

We construct finite values with a representative word |a|, a prefix σ and a computable product ·. We require

    n₀ · b = σb,             (σa) · b = a · ((b · a) · b),             (1)
    |n₀| = P,       |σa| ≡ P |a|,        |a · b| ≡ |a| |b|.             (2)

Then evaluate P as n₀ and application as ·. By (1) a weak step preserves the value literally. By (2) each word converts to its value's representative. Thus equality of finite values gives both directions. We do not need a unique representation for every unused value.

## Values and finite representatives

A stack nᵢ represents Sᵢ. The remaining values, called D, are ω and σᵏr for k≥0 and rigid r. The prefix σ increments a stack index, fixes ω and adds a prefix to a rigid value or a prefixed rigid value. Use actual prefixes on the corresponding words. Write T=S₁ P. Let |ω|=T, justified by T → P T. Hence

    T b ≡ T ((b T) b).                                               (3)

The rigid values are finite constructor trees from the following list. Here r is rigid and b is any value. The parameters i,j,k,m are integers in the indicated ranges.

| Constructor | Representative |
| --- | --- |
| J(r,b) | the application of the representatives |
| E, G, L(r) | T T, T P, T applied to the representative of r |
| Y(r,k), k≥1 | (Pᵏ R) P where R represents r |
| B(j,r), j≥1 | (P R) Sⱼ where R represents r |
| Kₘ, m≥2 | the finite word below |

Write B(0,r) for Y(r,1). Only positive indices are constructors named B. Define h₀(u)=u on words and

    hᵢ₊₁(u)=hᵢ((u Sᵢ) u),           Sᵢ u ≡ P hᵢ(u).                   (4)

The second formula follows by induction on i. For m≥2 put Uₘ=Sₘ P and take |Kₘ|=h_{m−1}(Uₘ). These are ordinary finite words. In particular

    Uₘ → S_{m−1} Uₘ ≡ P |Kₘ|.                                      (5)

Thus even a recurrent request has a finite representative defined without the product.

## Rigid application

Use raw J trees in the following definitions. Let

    X(t,c)=J(J(t,c),t),              Xᵢ(t)=X(t,nᵢ).

For rigid r define the tree C(r,k) as follows. Start t=Y(r,k). For i=k−2,k−3,…,0 in that order replace t by X(t,σⁱr), with no steps at k=1. Return J(r,t). Also form Dₘ by starting at

    Zₘ = J(B(m−2,Kₘ),σKₘ)

and applying Xᵢ in order i=m−3,m−4,…,0. Thus D₂=Z₂, D₃=X₀(Z₃).

Write κ(t)=Kₘ if t=Dₘ, and t otherwise. To compute Hⱼ(r) for rigid r, start at r and for i=j−1,…,0 replace t by κ(Xᵢ(t)). In particular H₀(r)=r. These are explicit finite tests. To recognize Dₘ, read the index m from a K marker at a proposed seed and check the entire tree. Trying just the finitely many markers in the input suffices. Likewise try the finitely many Y markers when testing for C.

Define r · b by forming J(r,b), with exactly these exceptions at the new root:

    C(r,k)                    gives Y(r,k),
    J(r,B(j,Hⱼ(r)))    j≥1   gives B(j,r),
    Dₘ                       gives Kₘ.                              (6)

These tests do not overlap. The last argument of C ends in Y on following successive right children through the constructed X nodes. For the second test it is B with positive index. For Dₘ it is either σK₂ or ends at σKₘ along that same chain. The marker determines the index and the displayed parameters are unique.

### Checks on the rigid rule

First verify (2) at rigid inputs without assuming (1). For Y, the word (Pᵏ R) P takes one step to (Pᵏ⁻¹ R) ((P (Pᵏ⁻¹ R)) P). Its last argument is the original word. Removing the remaining k−1 prefixes creates just the X nodes in C. For Kₘ, the word h_{m−1}(Uₘ) starts the calculation with (Uₘ S_{m−2}) Uₘ, then applies the transformations with indices m−3 down to zero. Substituting (5) gives precisely the representative of Dₘ. This proves that κ preserves conversion. In particular |Hⱼ(r)| ≡ hⱼ(|r|). For the B rule put R=|r|. Then

    (P R) Sⱼ → R ((Sⱼ R) Sⱼ) ≡ R ((P hⱼ(R)) Sⱼ)

by (4). This proves (2) in the last case.

We need literal computations as well. These checks concern only newly made nodes and work even on arbitrary raw inputs.

1. For rigid t, (t · nᵢ) · t = κ(Xᵢ(t)). No exception has a stack as last argument, so the first application is raw. At the second the C test is impossible, since the right input would have to contain the strictly larger left input. For the B test, Hⱼ(J(t,nᵢ)) contains t properly. Indeed the starting tree is not a seed Zₘ and cannot be any intermediate tree leading from a seed to Dₘ, since its last argument is a stack. Successive X operations cannot reach a Dₘ from it. To see this, strip matching outer X nodes from a proposed equality. An X node cannot be a seed, whose left child is a B or Y symbol. Thus Hⱼ uses no κ change on this input. This rules out t=B(j,Hⱼ(J(t,nᵢ))). Only κ remains possible.
2. In building Dₘ from the seed with · instead of J, no replacement occurs before the final node. At the seed the last argument is prefixed, so only D₂ could match, exactly when m=2. At later stages use check 1. Distinct seeds have different markers, and no proper stage already equals its own final tree. The calculation ends at Kₘ.
3. In building C(r,k) the inner X(t,σⁱr) are raw. At each stage t is the initial Y or one of those X trees. It contains r properly. At the first product t · σⁱr with i>0, the right input has a prefix at the root. This excludes the Y and B tests, since each requires a rigid right input. For i=0 a match with C(t,k′) would require the right input r to contain t, which already contains r properly. The first product cannot be a Dₘ either. For D₂ one would need t=Y(K₂,1), but an inner step requires k≥2. For larger m one would need t=J(u,n₀), impossible for these t. If i=0 the B test also fails, since Hⱼ(t) contains r properly. Here t is neither a seed nor a stage from a seed, because the inner X operations use nonstack second inputs and the starting symbol is Y. At the second product the C test again fails by size. Its right input t is neither a positive B symbol nor a prefixed value, and the last argument of its left child is a nonstack. This excludes the other tests. Thus the final J(r,t) alone triggers the Y rule.
4. Both products in (r · ω) · r are raw. For the first, no test ends in ω. For the second, use the same size argument as in check 1 with J(r,ω). This cannot be a seed or an intermediate stage. No Dₘ matches. Also E · ω is raw.

For example Y(r,1)=r · Y(r,1) and K₂=Y(K₂,1) · σK₂. The second equality checks the first positive stack beyond the fixed prefix ω.

## Products entirely in D

Before multiplying by stacks, define ω · ω=E and ω · r for rigid r. Remove outer X(t,ω) nodes as long as possible, leaving q. Return E at q=J(E,ω), G at q=G, and L(q) otherwise. This is a finite test by size. By check 4 and (3), ω · r=ω · ((r · ω) · r). At b=ω the right side of that same law gives ω · J(E,ω)=E. The exceptional values preserve (2) by (3) with b=T and b=P, using P T≡T.

For ω · b with b a positive prefix on a rigid value, compute ω · ((b · ω) · b). For a positive prefix σa on the left use (1) as written. Induct on the sum of the prefix counts, taking zero for ω and processing left ω last at a given sum. Every product in D is rigid. For left σa the first inner call has smaller sum, the next is rigid application, and the last call has smaller sum. For left ω the first call was just covered at the same sum, and the rest uses rigid application and the rule for ω on a rigid input. This also proves (2) by induction.

## One stack and one input in D

Put Fⱼ(a)=a · nⱼ and gⱼ(a)=nⱼ · a for a in D. Extend Hⱼ from rigid values to D in stages by setting H₀(a)=a and

    Hⱼ₊₁(a)=Hⱼ(Fⱼ(a) · a),         gⱼ(a)=σHⱼ(a).                   (7)

We define each Fⱼ before the next H. All Fⱼ are rigid, as are Hⱼ for j positive. For rigid a keep rigid application as Fⱼ(a). Check 1 shows that (7) agrees exactly with the earlier definition of H on rigid values. Thus (7) gives (1) for stack operators by construction. It also respects (2) by (4) and induction.

* At j=0 give F₀(ω)=G and F₀(σᵏr)=Y(r,k), k≥1. The right side in (1) for the latter is (σᵏ⁻¹r) · Y(r,k), which is Y(r,k) by check 3. For ω it is ω · G=G. The representatives are as defined.
* For j≥1 give Fⱼ(σr)=B(j,r). Its equation asks for r · Fⱼ(σHⱼ(r)), so (6) verifies it literally. The representative is the defining word.
* For j≥1 and a a positive prefix on a rigid value, give Fⱼ(σa)=a · B(j,Hⱼ(a)). Give Fⱼ(ω)=ω · B(j,Hⱼ(ω)). These are products in D. Since gⱼ(a)=σHⱼ(a) with Hⱼ(a) rigid, the preceding case computes Fⱼ(gⱼ(a)) as exactly the B shown, also for a=ω. This is (1). By the step on the representative or by (3) the result satisfies (2).

No case invokes an unknown product at that stage. In particular the test for B in rigid application used only the original explicit H on rigid trees.

## Two stacks

Write N(i,j)=nᵢ · nⱼ. Use N(0,j)=n_{j+1}. Set N(1,0)=ω and N(m,0)=σKₘ for m≥2, justified by T and (5). At the zero column (1) requires

    N(m,0)=n_{m−1} · N(m,0).

For m=1 this holds by σω=ω. Otherwise (7) first forms F_{m−2}(σKₘ) · σKₘ, then proceeds through the lower indices. By definition the first operator is B(m−2,Kₘ), including m=2. Checks 1 and 2 give the inner result Kₘ after all these applications. The outer prefix gives σKₘ as required.

For i,j positive use (1). Its first inner product is N(j,i−1), which has smaller sum and by induction belongs to D. The remaining calls are mixed and the answer is again in D. This proves termination and (2) at every stack pair. The value argument now proves the theorem.

The procedure is for this fixed P alone. In particular the construction uses the precise repetition of b on the right of (b a) b. It supplies no algorithm for general right subtrees and no conclusion about [all single binary letters](../research/questions/Q005.md).
