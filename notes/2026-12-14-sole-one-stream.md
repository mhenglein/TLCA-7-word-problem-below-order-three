# A decision procedure for the single letter P x y = x (y x)

14 December 2026 · [A226](../research/approaches/A226.md) · ordinary proof · [independent reading](../reviews/sole-one-stream.md)

**Theorem.** For P=λx y.x (y x), full untyped βη conversion of any two finite closed application trees of P is decidable. This includes pairs in which neither word normalizes. Only this fixed letter is being decided here.

The crucial word is the one from the [stack calculation](2026-12-13-stack-domain.md). Put S₀=P, Sᵢ₊₁=P Sᵢ and T=S₂ P. Then

    T → S₁ S₂ → P T,             T b ≡ T (b T).

Here → is the weak rule in any context and ≡ its symmetric transitive reflexive closure. The second equation follows by first replacing T by P T. By the [fresh-variable argument](2026-12-14-sole-fresh-count.md) this conversion is exactly the full one. We construct finite values that already satisfy both equations. In particular no program has to unfold T indefinitely.

## Finite values

Use the following disjoint constructors. The rules concern finite trees only.

* A stack value nᵢ represents Sᵢ.
* A special value ω represents T.
* A rigid value is E, L(r), or J(r,b). Here r is rigid and b is any value. E represents T T, L(r) represents T applied to the representative of r, and J(r,b) represents ordinary application of the two representatives.
* There can also be one or more prefixes on a rigid value. A prefix represents application of P on the left.

Equivalently the nonstack grammar is D ::= ω | r | S⁺(r), with r ::= E | L(r) | J(r,b), b ::= nᵢ | D, and S⁺ any positive number of prefixes. For the rigid input in the trimming rule below use the following finite loop.

    trim(r):
        while r has the form J(s,ω):
            r = s
        return r

Call all nonstack values D. Let σ increment a stack index, fix ω and add one prefix to a rigid or already prefixed rigid value. Let k count the stack index on stacks, zero on ω and rigid values, and the number of prefixes otherwise. When k(a)>0 write a=σc by removing one prefix. Write ⟦a⟧ for the representative just specified. Then ⟦σa⟧ ≡ P ⟦a⟧, including at ω.

The word “rigid” names a type of value in this construction. We only need decidable syntactic equality of values. We do not assume in advance that different constructors have inequivalent representatives.

## Application

Define a total operation a · b. We will verify

    n₀ · b = σb,               (σa) · b = a · (b · a),             (1)
    ⟦a · b⟧ ≡ ⟦a⟧ ⟦b⟧.                                          (2)

All equalities in (1) are literal. Here are the instructions, with their evaluation order proved below.

* For n₀ use σ. For rigid r return J(r,b).
* At ω · ω or ω · n₀ return E. At ω · r with r rigid, repeatedly remove a final ω by replacing J(s,ω) with s until impossible. Call the result q. Return E if q=E and L(q) otherwise.
* At ω · b when k(b)>0 return ω · (b · ω).
* For a=σc with k(a)>0 return c · (b · c), except that n₂ · n₀ returns ω.

The last two rules could be circular. We give a terminating order for them and verify (2) in that same order. For any use of the last rule from previously computed products, (2) follows from (P ⟦c⟧) ⟦b⟧ → ⟦c⟧ (⟦b⟧ ⟦c⟧). The exceptional product represents T by definition.

At ω · n₀ use T P ≡ T (P T) ≡ T T. In the trimming rule, each removed ω uses T (u T) ≡ T u. If the remainder is E we also use T (T T) ≡ T T. This proves (2) on those inputs. For the third rule, as soon as both products on its right have been justified, (2) follows from T b' ≡ T (b' T) for the word b'=⟦b⟧.

### Both inputs in D

All these products are rigid. Induct on k(a)+k(b), processing left inputs other than ω first at each sum. Rigid left inputs use J. If a=σc has positive count, b · c has smaller sum and is rigid. The following c · (b · c) also has smaller sum, since the second count is now zero. For ω against a positive count b, the inner b · ω is available at the same sum from the first part of the stage. Its result is rigid, and ω on a rigid value is already defined. This proves termination, rigidity and (2).

### Exactly one stack

Use mutual induction for the two orders of a mixed product, on the sum of the two counts. At each sum handle a left ω last. The result belongs to D, and is rigid if the left input belongs to D. At n₀ this follows from σ, and the rigid case is immediate.

* With a=σc a positive stack and b in D, b · c is a smaller mixed product with rigid result. Then c · (b · c) is mixed at smaller sum.
* With a=σc in D and b a stack, b · c is a smaller mixed product in D. Now c · (b · c) has both inputs in D, already settled irrespective of counts.
* At ω · b for b a positive stack, b · ω is a mixed product in D at the same sum with left input different from ω. The outer product is in the preceding section. For b=n₀ the explicit answer is E. It agrees with ω · (n₀ · ω) because n₀ · ω=ω.

In particular the identity ω · b = ω · (b · ω) now holds for any stack or positive-count member of D. For rigid b, b · ω=J(b,ω) and trimming removes the new final ω. For b=ω, ω · E=E. So the identity holds for **every** value. This handles (1) when σ fixes its input.

### Two stacks

Write N(i,j)=nᵢ · nⱼ. The positive-index equation, with one explicit exception, reads

    N(i,j) = nᵢ₋₁ · N(j,i−1).                                  (3)

When the inner value belongs to D the remaining operation is mixed and already available. For every j, N(0,j)=nⱼ₊₁. Directly N(1,0)=n₂ and N(1,1)=n₃. Every other entry with positive first index belongs to D, as the following construction proves.

Set N(2,0)=ω. Equation (3) gives N(1,2)=σω=ω. Therefore (3) holds even at the exception, since its right side there is N(1,2). To fill the remaining entries up to index three use this order.

| Entry | Inner entry in (3) | Remaining product if the inner value is a stack |
| --- | --- | --- |
| N(3,1) | N(1,2) | |
| N(2,3) | N(3,1) | |
| N(3,0) | N(0,2) | N(2,3) |
| N(1,3) | N(3,0) | |
| N(2,1) | N(1,1) | N(1,3) |
| N(2,2) | N(2,1) | |
| N(3,2) | N(2,2) | |
| N(3,3) | N(3,2) | |

Every row produces a member of D using only earlier results. For a new maximum m≥4, first fill N(m,j) for 1≤j<m. The inner entries N(j,m−1) are already in D. This also permits N(m,m), whose inner entry is N(m,m−1). Then fill N(i,m) for 2≤i<m using N(m,i−1). Next N(m,0) uses N(0,m−1)=nₘ and hence N(m−1,m), already computed. Finally N(1,m) uses N(m,0). These exhaust the new entries. Thus the whole construction terminates and proves (2). This argument does not need an oracle for the stack table.

## Correctness

All instances of (1) now follow from the defining instructions, the exception check and the identity at ω. Evaluate a closed word by replacing P by n₀ and application by ·, from the leaves up. Equation (1) makes this value invariant under every weak step at any position. Consequently equal words have identical values, using the fresh-variable theorem for the full relation. Conversely (2) gives a finite conversion from any input word to the representative of its computed value by induction on the input. Two identical values therefore prove equality. Termination and syntactic comparison of finite values give the decision.

For a divergent control, T and P T both give ω. Also T P, T T and T (T T) all give E. For a negative control, S₂ S₁ gives N(2,1)=N(1,3). In detail, N(2,3)=n₁ · N(3,1) has exactly one prefix on a rigid value, because N(3,1) · n₀ is rigid. Thus N(3,0)=N(2,3) and N(1,3)=σN(3,0) has exactly two prefixes on a rigid value. It differs from ω, as in the [direct separation](2026-12-14-sole-fresh-count.md#a-divergent-pair-separated-by-a-finite-test).

The argument concerns **one particular letter**. It relies on the formula for its action on a second input and the single exceptional stack cycle. The [general question](../research/questions/Q005.md) remains open.
