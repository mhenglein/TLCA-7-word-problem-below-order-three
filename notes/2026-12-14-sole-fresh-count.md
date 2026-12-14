# What a fresh final variable remembers

14 December 2026 · [A225](../research/approaches/A225.md) · ordinary proof · [independent reading](../reviews/sole-one-stream.md)

Write P⁰a=a and Pⁿ⁺¹a=P(Pⁿa). Use only application, variables and a single proper binary letter P. A weak step replaces a fully supplied P by its body on its arguments anywhere in this syntax. A join is a common weak reduct. For each of the following choices of P, two words have βη-convertible lambda translations exactly when they have a join. The words may be open.

1. P x y=x A(x,y), with A=y V₁ … V_d for d≥1. The Vᵢ are arbitrary trees on x,y.
2. P x y=y V₁ … V_d for d≥1, where at least one Vᵢ is literally x or x y. Other Vᵢ are arbitrary.

For instance this covers both P x y=x (y x) and P x y=y (x y). No exchange of the roles of the two arguments is assumed.

## The fresh-variable test

By [C019](../research/claims/C019.md) a finite proof of full conversion uses only variable matches, application splits, head steps and fresh tests. Joins are closed under the first three by reflexivity, reduction in contexts and prepending steps. We prove the stronger test rule

    if s z and t z have a join, then s and t have a join,

for z absent from both words. This suffices by induction on the finite proof. Conversely weak steps translate to β reductions. In particular we may use full conversion under binders in the statement.

**First family.** Every reduct of s z has the form

    c (z w₁ … w_{kd})         with s →* Pᵏc,

for some k≥0. For k=0 the displayed argument is z. Initially take k=0 and c=s. An internal step in c can also be made under the k prefixes. An internal step on the right preserves the length of the application spine starting at z. A root step requires c=P b and gives b applied to the old right side with exactly d further arguments appended, by the formula for A. Use k+1 and b. These are all possible steps. In particular no inspection of the terms wᵢ is needed. At a join the final argument has the same number of applications on both sides. Since d>0, the two k agree. Unique parsing of the application gives the same c, so Pᵏc is a join of s,t.

**Second family.** Induct on the sum of the two path lengths to the given join. Until the first root step the word has the form s' z with s →* s'. A root step requires s'=P a and leaves a word with head z and exactly d arguments. All further steps are in those arguments. The same description holds on the other side. If only one side fires, the other still has an operator free of z, whereas the fired side's operator contains z. This is impossible. No firing on either side gives a join by removing the last z.

When both sides fire, write s →* P a and t →* P b. The selected arguments in the join give a join of a,b in the x case. In the x y case they give a join of a z,b z whose two paths together are strictly shorter than the starting paths. Indeed at least the two root steps have disappeared. The variable z remains absent from a,b because weak steps introduce no new variables. Induction gives a join of a,b. Put back P to finish.

The positive depth in the first family matters for counting. For A=y the old length would remain zero. This observation only concerns that proof. In the second family the body y ((x x) y) does not have either selected argument. The same test there would recover a join of (a a) z and (b b) z. Cancelling a double would require a separate proof.

## A divergent pair separated by a finite test

Take P x y=x (y x) and Sᵢ=PⁱP. Say a closed word exposes k prefixes if it has a reduct Pᵏv. Every further reduct keeps these prefixes. Therefore by [weak confluence](../formal/FrontierResearch/WeakOpen.lean#L169) and the theorem, equal words expose exactly the same prefix counts.

A product a b exposes one prefix exactly when a weakly normalizes. Indeed every closed weak normal form is a stack Sᵢ. If a reduces to Sᵢ, each step Sⱼ₊₁ w → Sⱼ (w Sⱼ) removes one stored prefix until the operator is P. Conversely follow a reduction of a b to P v. After k root steps its operator c satisfies a →* Pᵏc, by the same left-side induction as before. At the endpoint c=P, proving the assertion.

Consider the two words from [A221](../research/approaches/A221.md),

    T=S₂ P,          U=S₂ S₁.

By [the stack table](2026-12-13-stack-domain.md) neither weakly normalizes. By nonerasure neither has a βη normal form. But

    T → S₁ S₂ → P T,

so T exposes every prefix count. In contrast

    U → S₁ (S₁ S₁) →* S₁ S₃ → P (S₃ P)
      →* P² ((S₃ S₁) P).

Here S₁ S₁ reduces to S₃ and S₃ P reduces via S₂ S₃ to S₁ (S₃ S₁). The product (S₃ S₁) P exposes no prefix because S₃ S₁ has no entry in the stack table. By weak confluence, any three prefixes exposed by U would survive at a common reduct of this last word. Hence U exposes precisely zero, one and two prefixes. This excludes T ≡ U for full βη conversion. The same argument accepts T ≡ P T directly.

The coincidence theorem reduces these families to weak conversion. It does not by itself decide that relation. The general [one-letter question](../research/questions/Q005.md) includes still other bodies.
