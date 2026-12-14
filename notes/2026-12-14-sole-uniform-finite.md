# When there is no growing unary index

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · ordinary proof for review

**Claim.** For P x y = x (y x x V₃ … V_d), d≥3, it suffices
that the tails, arbitrary application trees on x,y, contain
neither x x nor y y. There is one decision procedure given
the letter and two finite nonempty closed P-trees for full
untyped βη equality, including two divergent inputs.

Use the [positive-pair cut](2026-12-14-sole-uniform.md), including
its definitions and notation. The additional case here is R=0,
meaning that no tail contains (y^u x) y for u≥2. In this case
we first get *finitely many* constant and unary rules. We need
a further argument since equality can still compare unbounded
lists of frames and a path to an inert constant is no longer
assured. The key is to prove that equality has a finite automaton
when one input symbol is read per **left projection**. Its states
can refer to finitely many unknown facts. To remove them from
the algorithm we try every finite table of the specified size
and check closure under the proof rules.

## 1. Reduction to finitely many rules

The two product inductions need only the bottom-pair exclusions.
If d=3, V₃ can now be a stack on a pair of stacks. At F_i the
third product with stack n_t gives Q_t(K(i,i−1)), a rigid
value. At i>1 the outer H_{i−1} supplies a J. At i=1 the entire
right side may have root Q_t. In just this case open that Q_t
once to J(F₁,A(F₁,n_t)). Replacing the F₁ rule this way preserves
congruence in both directions by the unchanged unary equation.
Use the resulting rules for projection and common reducts.
The left observation here is still one star followed by F₁,
and there are no other literal constants. The bound on b is
unchanged by a unary opening. All other root shapes, including
d>3 with a stack in third position, are as before. Thus §§1–4
of the positive-pair argument apply, with the same s and a.
Delete the rules at the positive stops.

Take k=s+2h+10. No F_i with i>1 can supply a larger F subscript
since its numerical operators giving a zero-column record are
y^u x with u≤1. The height bound handles F₁ and j<s handles
E_j. Hence F indices <k and positive sizes ≤k+h+2 suffice,
with the same positive restriction. There is no need to reach
a stopped constant. Choose the largest Q and Z indices of the
inputs and retained active definitions, including zero in each
maximum. Allow Q through the first maximum and Z through the
larger of h+1 and the second maximum. By [Lemma 7](../paper/length.tex)
the only possibly large unary calls from Z_m have index m+u−1
with u≤1. Q indices cannot grow. These finite ranges are closed
under exposure. Extra rules outside them can be dropped on these
inputs by the common-reduct argument of the deletion principle.

Work entirely in this retained system. Literal stacks in the
inputs and the finite rules also form a finite set. A rigid
constant is active with J opening or inert. Every unary name
opens to a J with its parameter on the left. Its formal rule on
a rigid hole p uses only stacks, nonstack prefixes, J, unary
names and copies of p. No K occurs in such a rule. The following
proof uses these properties and common reducts, independent of
the numerical cut.

## 2. Descriptions and their finite operations

Use a finite set B of rigid bases consisting of the available
K's and all rigid subterms of the inputs and active K definitions.
Let L be the exposed left child, undefined at an inert K. Then
B is closed under defined L, since the left child of a unary
name is its parameter.

Use as frames each unary symbol on p and every proper rigid
context (different from p) that is a subterm of a unary right
side on p. Here "proper" allows the whole right side. A rigid
context contains p on its left path. Define its length ℓ to be
the number of L steps to p, counting a J and a unary symbol
as one each. Thus L on a proper context goes to a literal
subcontext, and lengths add under substitution. Include any
missing proper left derivatives of frames. The resulting
alphabet is finite.

A rigid description is a word of frames, outermost first,
ending in one base. It denotes iterated substitution. A general
description is a stack or a natural number of prefixes over a
rigid description. Test sort, stack index and prefix count
directly, leaving rigid equality. In particular a frame has a
rigid argument. The codes need not be unique.

At a fixed outer frame Γ with remaining rigid suffix w, the
root sort and name, if present, are fixed. Its parameter for
a unary root and its exposed children are fixed expressions
on w. Each is a stack or a fixed prefix count followed by
a fixed frame word on w. For a literal J take its children.
For a unary root on a subcontext D[p], use its formal rule
with D[w] at the hole. Stripping consecutive prefixes exposes
a subcontext or p. Composing with D adds at most a fixed
frame word. At a base the same operations give fixed ground
descriptions, using its subterms, a K definition, or a unary
rule on a parameter base. All these tables are computable.

## 3. Removing a parameter

For formal equality take p as a new inert rigid constant and
omit all K's, keeping the unary equations. The same projection
and common-reduct facts hold. A rigid description v which is
not equal to a member of B satisfies

    v ≉ C[v]   for every proper rigid context C on p.

Indeed if ℓ(C)=n>0, equality gives Lⁿv≈v by projection. It
also supplies all n steps, since an inert constant cannot
match an exposed J. Iterate to get L^{qn}v≈v for every q.
But every sufficiently long defined left path in v reaches B
and stays there.

For such a v and rigid contexts C,D we have

    C[v] ≈ D[v]   iff   C[p] ≈ D[p] formally.

Substitution proves the reverse implication. For the forward
one allow all value contexts and induct on common reduct size.
If one context at the root is p then both must be p, by sort
and the preceding inequality. Stacks and common prefixes are
immediate or strip to a smaller comparison. With two proper
rigid contexts, a common reduct retaining a unary root forces
the same symbol and a smaller comparison of the parameters.
Otherwise the reduct has root J. Expose on both sides first,
repeating earlier parameter reductions on each copy. The two
smaller comparisons are again between contexts on v, since
unary rules contain no K. Apply induction and restore the
root equations formally. This proof allows different numbers
of occurrences of p.

## 4. Existence of a regular equality relation

Encode a frame Γ by the successive tags (Γ,0), …, (Γ,ℓ(Γ)−1)
and a base by its own single symbol. A current tag (Γ,i)
denotes the residual frame LⁱΓ before the suffix following
that whole frame. Codes starting at frame boundaries form a
regular language. Compare two codes synchronously, padding
the shorter after its last symbol with a fresh blank. A
language of such paired words is called regular when it is
accepted by a finite automaton.

First, a suffix v has the finite annotation

    S(v) = { b in B | v ≈ b }.

At a base this is a fixed subset. For Γu, n=ℓ(Γ), test each
b∈B by requiring b′=Lⁿb to be defined, b′∈S(u), and
Γ[b′]≈b. These conditions are necessary by projection and
sufficient by congruence. This works for residual frames too.
Only finitely many ground truth values are involved. Thus
annotations can be computed from right to left given the
finite table, or guessed at every position and verified by
a finite automaton. For a tag, the suffix after the whole
frame is at bounded distance. One can check all such local
requirements by retaining a sliding window of the maximum
frame length plus one. Missing frames cause no problem if
the alphabet is empty.

When one side reaches a base, the other annotation decides
the pair. Otherwise call the residual frames Γ, Δ and their
remaining suffixes u,v. Interchange sides if necessary so
n=ℓ(Γ)≤ℓ(Δ). Put T=LⁿΔ, allowing the hole. Then

    Γ[u] ≈ Δ[v]
      iff  u ≈ T[v]  and  Γ[T[v]] ≈ Δ[v].

Left projection gives the first requirement, and substitution
and transitivity give the rest in both directions. The second
test is finite given the annotations. If S(v) is nonempty
use any member b and the truth value Γ[T[b]]≈Δ[b].
Otherwise use the formal truth value Γ[T[p]]≈Δ[p] by §3.
There are only finitely many choices of residual frames.
The first requirement advances **both** tracks by exactly n
tags. One side starts a new frame or base, and the other
either does likewise or continues at its residual tag.
No unbounded position difference is remembered. This gives
a finite automaton with bounded lookahead for exact equality,
checking annotations through the end even after reaching a
base. The truth values used in this existence proof are
not assumed computable.

## 5. Computing an automaton uniformly

Enumerate every Boolean assignment to the finite table in §4.
For z bases and f distinct residual frames we need at most

    z² + fz + f²(z+1)

bits. These are the base comparisons, the frame comparisons
with a base at its determined derivative, and the ordered
residual-frame tests on a base or the formal hole. Undefined
derivatives fail directly. Keep the original orientation for
a tie of lengths or two bases. Always take the least listed b
when several occur in S(v). With *any* assignment, backward
induction uniquely determines the annotations. The construction
therefore gives an effective finite automaton even for an
inconsistent assignment. Determinize it by tracking the subset
of possible states. Read its relation U only on pairs of valid
rigid descriptions. Extend it to general descriptions by
literal stack equality, sort agreement and stripping equal
prefix counts. Check the following implications universally
on rigid descriptions.

1. Identical literal K roots belong to U, including inert ones.
2. Matching unary roots with parameters related by U belong
   to U.
3. Two exposable roots whose respective left and right
   children are related by the extended U belong to U.

There is a finite check. Fix the two first frames or bases,
leaving at most one arbitrary suffix on each side. By §2
each test applies the automaton to fixed words or prepends
fixed words to these suffixes, after any direct sort tests.
On a padded pair of suffixes this again defines a regular
language. To simulate the test, delay the streams by the
two fixed prefix lengths, buffer at most their maximum,
and flush at the end with blanks as needed. A fixed ground
track can instead be supplied from a finite counter, ignoring
unused input. Require valid suffixes, treating a base as
leaving only the empty suffix. Intersection and complement
then give a finite automaton for violations of each implication.
Check emptiness by reachability of an accepting state.

Every passing relation contains all true pairs. Induct on a
common reduct as in §1 of the positive-pair proof. A literal
K reduct uses rule 1, a retained unary reduct uses rule 2,
and a J reduct uses rule 3 with smaller child reducts. Prefix
stripping and stacks are handled by the extension. Conversely,
true equality itself passes by congruence, and has such an
automaton by §4.

Take the intersection of all passing automata. There are
finitely many candidates. At least the actual truth table
passes and gives exact equality. Since every passing relation
contains equality, the intersection gives exact equality too.
This constructs an automaton for the chosen finite signature
without knowing any of the truth values. Its use on the two
input descriptions decides the original question for this
letter. The finite signature itself may depend on those inputs.
No practical running time is asserted.

This establishes the claim subject to the stated value and
cut lemmas. It does not treat arbitrary one-letter syntax.
In particular x x or y y in a tail invalidates the mixed
bottom-pair argument used for the products and the support
calculation. The [general question](../research/questions/Q005.md)
remains **open**.
