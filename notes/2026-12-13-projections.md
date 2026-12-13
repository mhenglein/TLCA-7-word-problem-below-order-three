# Can one word supply both projections?

13 December 2026 · ordinary proof candidate for [A004](../research/approaches/A004.md)

**Claim.** Fix any closed word G over all proper unary and binary atoms. The nonempty application trees whose leaves are G cannot include both a term convertible to K and a term convertible to I. Here conversion means βη of the lambda translations. This would also exclude producing both Boolean selectors, since the second selector applied to itself gives I.

Allow free variables as additional inert leaves during the proof. Weak steps contract only saturated atoms. A stack over s is s prefixed by zero or more bare binary atoms, associated to the right. Write S(g) for all s such that g weakly reduces to a stack over s. Thus g belongs to S(g). Members inherit the free-variable bound of g. S(g) is closed under weak reduction and under peeling a bare binary prefix. By uniqueness of closed weak normal forms, S(G) contains at most one bare atom. Every stack over an atom is already weakly normal.

**Closure.** For any set S closed under weak steps and peeling, all application trees over S together are closed under weak steps. Contracting inside one leaf stays inside S. At a redex straddling leaves, the unary argument is a tree over S. For a binary redex (B u) v, v is such a tree. Either the left subtree was split at its root, giving u directly, or B u was a leaf and peeling gives u. Every instantiated body is made of those argument trees alone. Induction over the surrounding context finishes the proof. Unions of eligible leaf sets are eligible. No normalization is needed.

**Observing a variable.** Suppose an application tree over finitely many open words g has translation convertible to the free variable x. Then x belongs to S(g) for at least one of those words.

Here are details needed because η can obscure a bare variable. The translation has β-normal form by untyped βη Church-Rosser and equivalence of β- and βη-normalizability. That form η-contracts to x. It therefore has shape λz₁…zₙ.x N₁ … Nₙ with each Nᵢ η-convertible to zᵢ, for some n ≥ 0. Indeed, η steps inside the arguments leave the head intact. Removing a leading binder removes the last argument, which must by then be precisely its variable. No other steps in the β-normal form can remove the head.

Append n distinct fresh variables v₁,…,vₙ to the input tree. Its normal form now has head x applied to n arguments, the ith convertible to vᵢ, by substitution of variables for the zᵢ. Run leftmost β reduction up to the first variable head. Every saturated atom on the spine consumes exactly its arity in successive head β steps, implementing one weak step. It cannot stop at a partially applied atom before the variable head, since then a leading lambda would persist through β normalization. It cannot run forever by leftmost normalization. Thus weak steps reach x R₁ … Rₙ, where Rᵢ converts to vᵢ. Once a variable heads the term, only its arguments can reduce.

By closure the resulting expression is a tree over the union of S(g) and the probes. Its leftmost leaf in this decomposition is either x alone or x applied to a nonempty initial segment of the Rᵢ. It cannot be a probe. The second case is impossible because R₁ must contain v₁ free. Otherwise a reduction to v₁, guaranteed by Church-Rosser, would introduce a fresh free variable. No S(g) contains a probe. This proves the observation, also when n = 0.

**Forcing a binary atom.** Suppose a tree U over G converts to K. With fresh x, U x converts to λy.x. Follow just the saturated weak head steps. This terminates since they are groups of leftmost β steps of a β-normalizable translation. The head cannot be x applied to any arguments, since no such term reduces to a lambda. It cannot be a closed atom, since x must survive. It must be B t for a bare binary B and some t containing x.

Apply closure to S(G) together with x. In this tree B t cannot be a single leaf, so B belongs to S(G). In particular G has a weak normal form, even though this was not assumed. Now B t y contracts to the proper body b[t,y], convertible to x for fresh y. The observation applied to generators t,y forces t to reduce to a stack over x. That stack is still a tree over S(G) and x. Every binary prefix on the path to x must be a separate leaf, since a larger leaf containing x cannot be closed. Hence every prefix is B, the only bare atom available.

The body b must use its first argument, or x would disappear. If it also used the second, replace t by its stack over x. Now b[t,y] is an application tree of x,y and copies of B alone. Every abstraction in its translation uses its bound variable. This property persists under capture-avoiding β and η contraction, by substitution and inspection of η. Neither rule can then lose a free variable. But y is free and the term must reduce to x. Contradiction. Thus B ignores its second argument.

**Excluding I.** No s in S(G) can convert to I. Otherwise replace that suffix in a reduct of G by I, obtaining a generator G′ convertible to G and already in weak normal form with terminal unary I. The same U construction over G′ would force a bare binary in S(G′), which is impossible.

If another tree over G converts to I, follow saturated weak head steps as before. The result is closed, so is an atom or a partial binary D v. It remains a tree over S(G). It cannot consist of one leaf by the preceding paragraph. Hence D is a bare atom of S(G), necessarily B. But B v ignores its next argument. Applying to a fresh z cannot yield z under βη conversion. This finishes the exclusion.

## Dependencies and limits

The external lambda results used here are Hindley and Seldin, *Lambda-Calculus and Combinators, an Introduction* (2008), Theorems 3.22 (leftmost normalization), 7.13 and 7.14, and Corollary 7.16.1 (βη Church-Rosser for conversion). They apply to open untyped terms. The closed weak normal form uniqueness used above is [checked separately](../formal/FrontierResearch/Origins.lean). The extension in this note is an ordinary mathematical argument. It has no Lean verification yet.

The literal terminal label itself is not βη invariant. A = λx y.x y and I show this. Neither the observation nor the two-projection obstruction decides the general word problem. An encoding could use two generators, different output data, or a surrounding context. No priority claim is made.
