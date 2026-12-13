# Comparing letters whose arguments are all leaves

13 December 2026 · [A171](../research/approaches/A171.md) · ordinary proof

**Theorem.** Take any finite alphabet of proper binary letters

    P x y = h a₁ … aₙ,     h,aᵢ ∈ {x,y},    n ≥ 2,

with applications associated to the left. Require both variables in each body and require y somewhere before the last leaf. The letters and their lengths can differ. There is a uniform decision procedure for unrestricted untyped βη conversion of the translations of arbitrary closed application trees over this alphabet.

Consequently **every single** left-associated binary body has a decidable word problem. For the boundary cases of this corollary use [C005](../research/claims/C005.md) for omission, [C001](../research/claims/C001.md) after η when the only y is last, and normal forms for y x. In the last case every binder in every reduct is linear. Each β or η contraction strictly decreases size and Church–Rosser gives the comparison. These reductions to other cases apply to a singleton. The mixed theorem above has its own hypotheses.

## 1. Why a list might suffice

For P x y = y x x, a step at P a b gives b a a. A long computation can retain many copies of a but introduces no new argument tree at this step. We compare the two children **before** running inside a long operator. Only contractions of **exact** roots P a b need to be stored. Here an exact root means that the entire word is (P a) b with a bare letter P at the head, arbitrary arguments a and b and **no trailing argument**. In this notation P alone is the letter. A contraction in P a b c is internal to the operator of the whole application.

A tempting extra shortcut is false. Let P x y = x y x and Q x y = y y y x. Both meet the hypotheses. With z fresh,

    (P Q) z  →  Q z Q  →  Q Q Q z.

Thus P Q ≡ Q Q Q by η. The first is partial and the second saturated. Discarding such comparisons would lose this equality.

## 2. A narrower separation

Use the [trace theorem C019](../research/claims/C019.md) for open words. Its [equivalence](../formal/FrontierResearch/Traces.lean#L177) covers unrestricted βη conversion by Church–Rosser. A finite proof may match a variable with itself, split two applications, take a head step on either side, or append the same fresh variable to both words if either is ready. A bare letter or a partial P a (exactly one argument) is ready. Everything else is unready. Charge one per split or fresh test on the longest charged branch. Head steps cost zero. All proofs are finite.

Free variable sets agree in any proved pair. A head step preserves the set because both arguments occur. Split takes unions and a test removes its fresh variable. This proves the assertion by induction. A head step on an unready application leaves an unready application, since a root result has at least two arguments. A variable at the head prevents any move. In particular if F is unready, every head path from F a stays of the form F′ a, with F′ unready and reachable from F. A ready word cannot move.

**Lemma.** A bare letter cannot equal a non-bare word. For a variable z, P z cannot equal an unready word.

Take a least-cost counterexample to either assertion, with either orientation. In the first case the bare letter forces a fresh test after any head steps on the other side. That side is still non-bare. Appending z makes it unready, even if it was partial. This gives the second kind of counterexample at smaller cost.

In the second case take any initial head steps on the unready side, reaching U. A split would match P with the operator of U, which cannot be bare since U is unready. This contradicts minimality. A variable match is impossible. A fresh test gives P z w against U w, with w fresh. Both words stay unready applications until a split. On the right the last argument stays w and the operator stays unready and lacks w. If the left side has yet to step, the operator comparison contradicts minimality for the second assertion. Otherwise the left side is exactly the body on variables z,w. It cannot move again. A last argument z cannot match w. If the last argument is w, its operator contains w because y occurs before the last leaf. Free variable sets rule out this split. This proves both assertions.

Two bare letters are equal exactly for identical bodies. Their closed translations are already βη-normal, so use Church–Rosser. The same test works for P z and Q z by abstracting z and using η. Two different variable names cannot match in such partials by the free variable test.

## 3. The finite test

Let A consist of all closed subtrees of either input together with a single variable z. Let N be the largest n among the letters in the inputs. Use all words of the form

    a₀ a₁ … aₖ,     aᵢ ∈ A,    0 ≤ k ≤ N+1,

with k ≤ N required for a closed word. Existence of one such representation suffices. For an application in this set its last argument belongs to A and its operator is in the set. Indeed peel the last entry or, for k=0, take children of a closed subtree. Peeling reduces k by one, so even a newly closed operator meets the shorter bound. In particular every partial stores just a member of A and every exact root P a b has both arguments in A.

Start with all identical pairs. On this finite square repeatedly add the conclusion whenever all required pairs for one of these options are present.

1. Split two applications into their corresponding children.
2. If an entire side is P a b with exactly two arguments, replace that side by its body on a,b and require the resulting pair.
3. For two closed words with at least one partial, require the pair after appending z on both sides.

Stop when no pair is added. A replacement has at most N arguments from A after its first entry, and the extra slot admits a fresh test on a closed pair. No transition leaves the square. Every insertion gives equality by congruence, β or extensionality. In particular an unproductive cycle does not certify itself.

## 4. Why no proof is lost

Induct on the cost of a four-rule proof between words in the square. Consider the two head paths down to its first rule other than a head step. On each side retain the initial sequence of exact root steps. Each starts with exactly two arguments and has its result in the square by the bound above. The sequence can contain more than one step, for instance on P P P with P x y = y x x. Option 2 replays it in reverse proof order. Head steps never consume the induction budget. Only the first split or test lowers cost. Once a step is internal to the operator of F a, that operator must be unready. It stays unready. Hence the omitted suffix only changes F, keeps a fixed and cannot change readiness. The words after the retained prefixes are in the square. The words after the omitted steps need no size bound. For example, with P x y = y x y, the move P P R S T → R P R S T is internal to the operator, so we store neither this transition nor its result as a prerequisite. The last argument T stays fixed.

* A variable match was already identical.
* At a split, prefix the proof for the operators by both omitted paths inside the operators. The last arguments are unchanged. These two proofs cost strictly less. The children before the omitted paths are in the square. Induction and option 1 apply.
* At a test, move the omitted paths into the test premise by reattaching the fresh variable. The partly evaluated pair, before these omitted steps, still has a ready side and equal free variable sets. If a side is bare, the lemma and normality give identity. If a ready side is open, it must be P z. The lemma and free variables force the other side to be Q z, again giving identity. Otherwise both words are closed and at least one is partial. Rename the fresh variable to z in the premise. Its proof costs strictly less even after restoring the omitted paths, so induction and option 3 apply.

Thus the least closed set contains every true pair. This decides the problem without a bound on head reductions or an assumption of normalization. For instance P x y = y x x has P P P → P P P. The algorithm accepts P P P against itself and rejects it against P by the lemma.

## Limits

The proof allows arbitrary mixing only under the displayed conditions. An argument such as (y y) in a body can create a new stored argument. Even the first such step may leave the proposed set A. The argument does not decide arbitrary one-letter bodies. The four rules and Church–Rosser have Lean proofs in this repository. The finite comparison above is an ordinary argument.
