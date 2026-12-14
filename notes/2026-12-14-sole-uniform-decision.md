# A uniform word decision for P x y = x (y x V₂ … V_d), d≥3

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-unary-pump-route.md) · ordinary proof

**Theorem.** The following question is
decidable uniformly. Input the letter

    P = λx y. x (y x V₂ … V_d),     d≥3,

with arbitrary finite nonempty
application trees V₂,…,V_d on x,y.
Input also two finite nonempty
application trees with leaves P. Are
their untyped lambda translations
βη convertible?

This includes a simultaneous positive
tie on both the ground and unary
equations. Both words may diverge.
There is no integer supplied for the
letter and no search for a time at
which an enumeration has stabilized.

## Decision and proof

1. Translate the words into the values
   of [the two-square presentation §1](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself).
   Its products terminate and both
   directions of the comparison hold
   by the word representatives and
   [C121](../research/claims/C121.md).
   This uses the y head and a nonempty
   list. In the present argument the
   initial x and d≥3 ensure the delayed
   products have the required shapes.
2. Use [the uniform ground cut §7](2026-12-14-sole-uniform-ground-pump.md#7-choosing-the-ceiling)
   on the two values. Use its positive
   restriction first and its finite
   box afterwards. This gives a number
   c for which one can keep exactly
   the K equations through c in both
   coordinates, with all unary equations,
   preserving the input comparison.
   Choose b≥2h+2 also covering c and all
   stack, K and Q indices in the inputs
   and these finitely many definitions.
   Here h is the maximum of one and
   the heights of the V. Forward
   reductions stay within b.
3. For that ground restriction choose
   i₀ by [the two unary systems](2026-12-14-sole-uniform-passive.md#2-necessary-observations-with-extra-symbols)
   and [unary retention §6](2026-12-14-sole-uniform-unary-move.md#6-getting-the-inclusion),
   including the levels in the inputs.
   Put w=8(h+d+3) and H₀=i₀+2w+1.
   Keep U_j and Z(j,−)=Z_{j−1} exactly
   through j≤H₀. Keep all S and Q.
   By unary retention, the comparison
   of the two inputs still agrees in
   both directions.
4. Only finitely many names are now
   needed by [the final bounds](2026-12-14-sole-uniform-per-letter.md#3-finite-decision-and-qualifications).
   In particular take the maximum of
   zero and all S indices in the inputs
   and retained K,Q,U,Z bodies. The S rules never
   increase that bound. Include free
   names in the finite support, with
   no opening. Apply the [finite
   comparison](2026-12-14-sole-uniform-spines.md)
   to this ordinary system. At U the
   longer left path to its argument
   uses literal J steps and possibly
   an active Q or Z with immediate
   left parameter. The two label
   cutoffs agree at that Z. Neither
   a separate ceiling nor an extra
   symbolic family is used by this
   algorithm.

All four operations are effective
given P and the two words. No
bound on reduction length and no
classification by normal forms is
needed. This proves the theorem.

## Why the two cuts can be computed

In both steps use a narrow band of
symbols below the current ceiling.
Ask whether each has an equal explicit
J with all relevant indices still
within the band limit. At a fixed
ceiling, the sets of successful types
and offsets decrease under inclusion
as the band moves up. So in an interval
one edge longer than the number of
questions, two consecutive sets agree.
The indices of this pair are never
used in the algorithm.

For every sufficiently large H the
pair gives retention from H+1 to H.
Choose one starting ceiling large
enough to accommodate the whole
interval. The implication between
successive ceilings holds above this
one even though different pairs may
prove it. Every finite common reduct
uses only finitely many indices.
This explains why descent from an
unspecified proof bound suffices.

The main difficulty is proving that
implication. Work on classes modulo
the old ceiling H. A proof can end in
the same unary name on different
arguments. Expanding that name can
increase proof size. Instead charge
its path length to the argument.
Positive walks left then decrease
the rank from distinct classes.

* On the ground one must recognize
  a large stack even in the middle
  of that walk. See [lowering a stack](2026-12-14-sole-uniform-lower.md)
  and [retention](2026-12-14-sole-uniform-ground-pump.md).
* For unary symbols, the corresponding
  large value is a long prefix on
  **any** rigid argument. An ordinary
  growing index can still occur on
  terms involving that prefix. Give
  the prefix [a separate ceiling](2026-12-14-sole-uniform-passive.md).
  A comparison on two symbolic
  expressions transfers to that system
  [without increasing proof rank](2026-12-14-sole-uniform-unary-rank.md).
  At bounded ordinary levels it thus
  needs retention only at **smaller**
  ranks in the new system. The argument
  [moves an arbitrary small presentation](2026-12-14-sole-uniform-unary-move.md)
  using this two-sided result. This
  is the step that eliminates the last
  count in the [per-letter decision](2026-12-14-sole-uniform-per-letter.md).

## Scope

This is an ordinary argument. It does
not provide a practical implementation
of the resulting bounds or a Lean
proof of the whole theorem. It leaves
other initial arguments, the shorter
case d=2 at untreated ties and more
general bodies outside the theorem.
The [general one-letter question](../research/questions/Q005.md)
is **open**. Can the two-argument
delay, whose inner value can have an
extra prefix, be handled uniformly?
