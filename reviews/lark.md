# Independent reading of the Lark extension

13 December 2026 · [review task](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/21) · [argument](../notes/2026-12-13-lark.md)

The independent AI reader of f680dba judged the argument incomplete. They challenged closure of the grammar under the binder in L L → λy.L (y y) → λy z.(y y)(z z). They suggested permitting open T and C arguments. They also requested a proof that omitted diagonal paths cannot change equality of listed O applications. They reported no direct contradiction in the equations or model construction.

**Closure.** The integrator disagrees with the proposed counterexample. The closed middle term is T₁(L) and the entire last term is L₁. The rule Tₙ(Lₘ) → L_{m+n} was already in the draft. It handles the open redex under the binder without using the redex as an independent closed argument. Section 1 now gives the induction on the enclosing constructor, including the analogous T₁(K) case. No open terms were added to the grammar.

The [de Bruijn oracle at 73ccd5f](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/73ccd5f4f3e8ef71add6a9ec5998e2675243b12a/experiments/lark/check_lark.py) gave exactly one step at each of the first two stages for both L L and L K. The decoded paths were L L → T₁(L) → L₁ and L K → T₁(K) → D with shape x x. Both round trips passed. This is a check on those examples only.

**Missing paths.** Section 6 now states the finite restriction lemma separately. It gives a model with no new connections between existing diagonal components. Any path in the union has finite length and would already appear at a finite stage. Thus it suffices to exhibit this one separating extension. There is no assumption about every other extension.

These are the integrator's responses. The independent reader did not endorse the revision. Status remains supported, with no Lean proof of this extension.
