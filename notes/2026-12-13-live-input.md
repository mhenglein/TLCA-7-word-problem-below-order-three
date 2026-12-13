# Why the HOT successor cannot be used literally

13 December 2026 · [A016](../research/approaches/A016.md) · ordinary argument

**Theorem.** Fix any closed untyped lambda term H. No closed word T over the full mixed alphabet satisfies

    T ≡ λx y.y H x

under βη conversion. This includes the successor from [Statman's CMU 88-33](https://doi.org/10.1184/R1/6477068.v1), PDF p. 6, where H is the fixed false selector. H need not have a normal form.

Here the question is the literal operation on an arbitrary input. A procedure working only on particular closed numerals would need a separate argument.

## 1. What exact recovery forces

Use an open word g built by application from variables and proper unary and binary atoms. Suppose a lambda context can return **exactly** the free variable x from g up to βη conversion. The context itself does not mention x freely. It may contain many holes for the same g, with capture-avoiding insertion.

By [the exact observation argument](2026-12-13-routing.md#3-trace-each-exact-observation), g weakly reduces to a stack

    B₁ (B₂ (… (Bₘ x) …))

of bare binary atoms over x, possibly with m = 0. Here we use the proof of that result, not merely its numerical bound. There is no preliminary replacement of x by constant functions. In the exact case the counts of supplied output binders and arguments are zero. The fresh probes in the proof handle any η expansions in the actual β-normal form.

Every Bᵢ must use its first argument. Otherwise contracting that partial application removes the only x in the stack. The filled context would then be convertible to x despite having no free x. This is impossible by Church-Rosser, since x is normal and contraction cannot introduce a free variable.

Contract each partial application once from inside out. Starting at R₀ = x this builds successive expressions of the form

    Rₖ₊₁ = λz.b[Rₖ,z]

with z fresh, where b is the next binary body in reverse order. Each b uses its first argument. Therefore the resulting term has x free, and **each of its abstraction subterms has x free when considered on its own**. Use bound names different from x throughout.

## 2. Why this property persists

The following two properties hold together for any step P → Q whose source has x free in every abstraction subterm.

1. Every abstraction subterm of Q has x free.
2. If x is free in P then x is free in Q.

Only membership in the free-variable set matters. Individual occurrences may be erased or copied. The hypothesis on abstractions is essential. For example (λz.a) x can erase x when a is a different variable.

For a root β step (λz.U) V → U[z := V], the function already contains x free. Substitution cannot remove x from U because z differs from x and substitution avoids capture. In every abstraction surviving from U it keeps the old free x. Every abstraction copied from V has its own free x. This works even if z is erased. For an η step the free-variable set is unchanged and only subterms are retained. For a step in a context the local result shows that any enclosing abstraction still contains x. This proves both assertions together.

Consequently **no forward reduct of the partially contracted stack contains a closed subterm**. A closed nonempty lambda term must contain an abstraction. An abstraction inside a closed subterm cannot have x free unless it is bound by a surrounding λx there, and those binders have been renamed away. Equivalently, an outermost abstraction of a closed subterm is itself closed.

## 3. Separate the two expressions

If T existed, take g = T x for fresh x. Apply it to the second selector K I. The result is convertible to x, so Sections 1 and 2 apply. On the other hand g would be convertible to λy.y H x. Every forward reduct of this last term is λy.y H′ x with H′ a reduct of H. The variable head never contracts, and the outer binder cannot η-contract. Each H′ is still closed. Let R be the term obtained at the end of Section 1. The path g →* R first takes the weak stack reductions, each translated to β steps, then contracts the partial applications. Hence R ≡ g ≡ λy.y H x. Apply [βη Church-Rosser](../formal/FrontierResearch/ChurchRosser.lean) to R and λy.y H x directly. The common forward reduct would both lack a closed subterm by Section 2 and contain H′ as one. This is impossible.

More generally the same argument excludes any λy.y U₁ … Uₖ with one argument exactly x and a different argument a closed term. Use the external k-argument projection to recover x. The head y persists and prevents an outer η contraction. The projection is a test, not a proposed extra atom of the input alphabet.

Mere head observation would be too weak. The open word x I has observable head x and a closed subterm I. It is already weakly normal and is no stack over x. Conversely a stack need not allow exact recovery. For D x y = x x the stack D x is convertible to λy.x x. An occurrence of x in this latter term always occurs in a fixed pair x x. In any context not otherwise containing free x, β substitution copies or erases only whole pairs. A pair has no redex and cannot be split by η, whose deleted argument must be a bound variable. Hence no contraction path leads to the isolated x.

## 4. A positive consequence for witnessed inputs

**Inert constant lemma.** The comparison in [A014](2026-12-13-closed-binders.md) also works when a finite set of new constant symbols with no rules is allowed anywhere, including under binders. Closedness is then relative to those constants. Here are the required changes.

- Give each additional constant head value ⊥ and its own nullary inert value, read back as that constant. The realizer induction holds at such a leaf because every expression realizes ⊥. There is no additional root rule. Template construction and substitution only replace the local variable. The constants stay fixed and can occur in ground equations.
- When labelling a reduct, keep a constant as a leaf. The shorter-list argument can still substitute into the labelled body because the constants are closed in this syntax. In the η test the fresh probe is separate from these symbols. Ground equations contain no probe and the test for a rightmost probe is unchanged.
- Represent the constants by distinct fixed free variables and rename all binders away from them. Forward contractions correspond in both directions because the new leaves have no rules and substitution never changes them. By Church-Rosser a conversion of the represented terms has a common forward reduct. That reduct can be read back by replacing the fixed free variables by their symbols. The converse follows by representing the two paths. Thus unrestricted conversion is exactly the one just decided.

This is the same abstract extension used in [A015, Section 1](2026-12-13-bare-k.md#1-a-test-for-reaching-an-abstraction). There is no substitution of a compound term for the constant in this use.

Fix two closed mixed words U,V. If U x and V x both have weak reducts that are stacks over the same fresh x, their βη equality is decidable given the reductions. Contract each stack from inside out as above. With x now viewed as a fixed inert constant, each resulting abstraction is closed relative to that constant. Use the inert constant lemma on this pair. Finally U ≡ V exactly when U x ≡ V x, by application in one direction and abstraction followed by η in the other.

The stack witnesses can also be found by breadth-first enumeration under a promise of exact recovery on both sides. Every finite term has finitely many weak steps. No bound on the search is claimed, and without the promise, failure to find a witness is inconclusive.

The obstruction in Sections 1–3 uses the external normalization facts listed in [A004](2026-12-13-projections.md#dependencies-and-limits). Section 4 additionally depends on A014. This argument has no Lean verification or priority claim.


## 5. Related argument and scope

Statman, [CMU 88-33](https://doi.org/10.1184/R1/6477068.v1), August 1988, printed pp. 3–5 (PDF pp. 6–8), defines head security and unrolling. The corollary on printed p. 5 gives a stack over x for M x from a particular head reduction of M x y. The proposition there starts the β separation of his rank hierarchy using the Hₙ examples on printed p. 2. This is an important precedent for the use of stacks. Here the premise is exact recovery by an arbitrary external test, and the conclusion concerns a different family of targets under βη conversion. In particular y H x is headed by y, so the specific head pattern in the corollary is unavailable in that order. This comparison of statements is not a claim of novelty.
