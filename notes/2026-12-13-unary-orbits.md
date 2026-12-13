# Deciding a recursive comparison by finite prefixes

13 December 2026 · [A008](../research/approaches/A008.md) · ordinary argument conditional on [C005](../research/claims/C005.md) and [C006](../research/claims/C006.md)

**Theorem.** Let a be any nonempty application tree with leaves y. Set P x y = (x x) (a[y]). For closed u,v over all proper unary atoms and all binary atoms omitting either argument, one can decide whether P P u and P P v are βη convertible. The same a occurs on both sides. For example, take L x y = x (y y) and G = L L. Since G converts to λx y.(x x)(y y), this decides G G u versus G G v for all such data.

By the [orbit lemma](2026-12-13-orbits.md) we need only decide whether the sequences from u and v under t ↦ a[t] meet modulo βη. We allow different numbers of iterations. Every iterate is an erasing-fragment word. If a is a leaf, compare the two inputs by the [eraser procedure](../output/pdf/erasing.pdf). Otherwise let h ≥ 1 be the number of forks on its leftmost path and H ≥ 1 its maximum root-to-leaf distance in edges.

## 1. A finite prefix before inert growth

Use the values and operation E from the eraser paper. Iterate t ↦ E(a,t) on the two evaluated inputs. This is exactly evaluation of the successive words, by evaluation at each fork. For each sequence record successive terms until a literal repetition or the first bare inert value. Include that first inert value. The ground equations preserve the distinction between bare inert and all other values.

This stopping rule terminates. For a tower of i constant binders over any base with i ≥ h, the left spine strips h binders and ignores all right arguments. W is fixed. Over an inert base the depth drops by h down to zero, after which every fork just pairs. For towers over an atom b, whenever i < h there are only h possible starting levels. Appendix A of the eraser paper shows that an update from each such level gives another tower over the same b, a tower over an inert core, or W. This includes K, whose output depth can increase. Each of the h outputs is finite and deterministic. Unless the sequence reaches W or an inert tower, it must revisit a low level, since high levels strictly decrease. W repeats and inert towers reach a bare inert value.

Compare the two finite prefixes at all pairs of positions using the paper's ground test on values. If any comparison succeeds, answer yes. A repeated value simply repeats its entire future. If either side stopped by repetition and the prefixes did not meet, answer no. The other side can only repeat its prefix or add bare inert values, and the repeating side never reached such a value.

## 2. When both sequences reach bare inert values

Let s,t be their first bare inert values. The update now just replaces each leaf of a by its argument and each fork by the pair constructor. No new symbol is created. Collect all ground equations reachable from s,t, including recursively those reached from right sides. Section 7 of the eraser paper proves finiteness and sufficiency by joinability. The same collection suffices for every future pair of iterates, since they use only pairing on s,t.

Take the subterms of s,t and both sides of all collected equations. Call these the listed terms. Compute congruence closure on them as in the paper. We need exact equality also on trees outside this finite list. Use a class as a new leaf for each final class of listed terms. Evaluate a constructor on class leaves by the class of a listed instance with those child classes, if present. Otherwise retain the literal constructor on its evaluated children. In particular, a constructor with any non-leaf result as child is always retained. Original nullary symbols here are all listed.

**Canonical-form lemma.** In the finite signature just described, two arbitrary ground trees have the same evaluated tree exactly when they are congruent under the collected equations. Once a canonical child is not a class leaf, no constructor above it can collapse it into a class.

For a proof use the set of all finite trees over the class leaves and the positive-arity constructors in which no node with class-leaf children matches a listed tuple. This is the carrier of an algebra. Interpret each original constant by its listed class. Interpret each constructor by the lookup just given. It lands in the carrier, since either the result is a class or its only new node failed the lookup. Stability of the partition gives a unique output on every matching tuple. Induction on a listed term shows that its image is its class. In particular this algebra satisfies every collected ground equation. Therefore every congruence derivation, including one that passes through unlisted terms, preserves the entire evaluated tree.

Conversely choose a listed representative for each class. Let r replace each class leaf in a canonical tree by its representative and retain the constructors. For every original ground term p, prove p congruent to r(eval(p)) by induction. A constant is in the class of its representative. At a fork or binder use the induction hypotheses on the children. A missing lookup leaves precisely the constructor of the child readbacks. For a matching tuple each such readback is in the class of the corresponding child of a listed instance. Soundness of the merges and congruence give that instance, then its result representative. Equal evaluated trees thus imply congruent inputs. This proof is in the unrestricted term algebra. Every actual equation replacement starting at a well-formed value preserves validity by Section 7 of the paper, so it gives the required equivalence on values too.

In particular a canonical non-leaf child cannot acquire a class representative by expanding or contracting symbols in the original terms. Such a representative would evaluate to a leaf, contradicting the first implication. An ancestor of that child fails its lookup and is again a non-leaf. Induct on the path to the root. This is why a single default value for missing tuples would be insufficient.

## 3. Why it suffices to inspect one exit per side

Start both sequences in their listed classes. Iterate the fixed shape a in this algebra. On each side record each class visited. Stop upon revisiting a class or obtaining the first tree that is not a class leaf, called the exit. This is finite because there are finitely many classes.

Compare all visited classes across the two sides. Any match gives yes. If the classes are disjoint and either sequence has no exit, answer no. Otherwise answer yes exactly when the two exits are identical.

To prove the last rule, measure only canonical trees in this algebra, never the heights of raw terms. Give class leaves height zero. Each exit has height in [1,H] since it is one evaluation of a on a class leaf. Some branches may have collapsed while others did not. Once a tree has positive height, applying a retains every new fork. Indeed every subtree of a contains a leaf, now replaced by a non-leaf, so the class lookup fails all the way up. The new height is the old height plus H. Equality after m and n more steps would therefore imply equal exit heights and m = n, since the positive exit heights differ by less than H. Literal substitution into a nonempty tree is injective, as one can inspect any fixed leaf position. Cancelling those m copies forces equal exits. Conversely equal exits witness intersection. This proves both implications and termination without any bound on βη reduction length.

## Examples and limit

With a = y y, starting at K alternates K and C(K). Starting at I stays at I, so G G K and G G I are unequal. Starting at M M with M x = x x gives an inert symbol X. Starting at (M M)(M M) gives the pair of two X values. These meet after one update from the first side, so G G (M M) and G G ((M M)(M M)) agree despite divergence. For D x y = x x, D D gives W and stays fixed.

This handles a prescribed recursive operator on the outside. It does not allow extra L atoms inside u or v. It does not treat a polynomial with occurrences of P mixed into the update. This argument is outside Lean, and there is no claim of priority.
