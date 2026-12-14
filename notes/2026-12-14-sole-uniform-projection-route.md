# Allowing the parameter on either side

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `6a6d09492d3b31bcf8a60fc13714bba525a045c7` · proposed argument before testing

In [the finite comparison](2026-12-14-sole-uniform-frames.md)
try dropping the requirement that every rigid subterm of an
opening containing the parameter p reaches it by the principal
path. Keep the actual unary openings J(p,T(p)). In the
[pure-comb decision](2026-12-14-sole-uniform-diagonal.md)
a pure y comb in position two can then be tried.

1. On actual classes project right and strip prefixes when
   the left child equals a ground sibling d from a template
   and the right is a nonstack. Choose left otherwise.
   This is a semantic test only. Include the templates at
   these finitely many d in an enlarged finite base set.
   At a unary name the projection is either to the parameter
   or to a fixed term in this extra set up to equality.
2. For parameters outside these base classes, a rigid frame
   containing the parameter should follow a fixed path to it.
   Prove by induction that all such applications stay outside.
   Repeat the formal cancellation argument using this path.
3. A false shortcut would be to assume fixed paths even on
   base parameters. Instead annotate equivalence to each
   base backwards along suffixes. When the suffix is in a
   base class, a frame on it belongs to a second finite set.
   Each element of this set returns to the first by a bounded
   number of projections or stops. Thus the last comparisons
   should require a bounded number of further tags on either
   track. Check closure for every Boolean assignment to the
   finite tests as before.
4. Check the product, support and unary changes at position
   two. In particular at zero a pure y comb supplies a
   positive n_u, so a large K(i,u) at F_i may occur.
   This can obstruct the positive stop even if the finite
   lemma succeeds. Check this separately. No term-level
   decision for that grammar is assumed.

### A proposed repair for V₂=Y_u

A large F_i supplies K(i,u). Let positive pairs of minimum
≤u pass alongside the usual region. All later positive
successors of one of these small minima retain a small
minimum, and there is no large extraction with small
minimum. Keep the weight max(i−1,j) on just these pairs.
At F stage k allow such weights through k−2. Let C be
the largest v with (x^v y) x in a mixed tail, or zero.
The new largest F jump should be ρ=max(R,C−1).
The indirect path at C>1 goes through K(k,u), then
E_{k−1} by a swap and copies of x y, then F_{k−1+C}.

At Z_m the second product now applies σ^{m+1}z to n_u.
This can introduce diagonal constants and also Z_{m+C−1}
through H_u(σ^m z). Try the same rise ρ. When C>1
find the copy by moving into a lower H through an x y
bottom, keeping the whole large prefix count.

The old additive distance argument need not apply in the
presence of new constants. Use the right prefix counts
on the exposed left path. Every periodic left path after
the K restriction has those counts bounded by a computable
maximum from the retained constant definitions. The
outer m layers of a Z_m right child show 0 through m−1
at known positions. If offset cancellation fails because
of a return to the parameter, the unmatched suffix must
then have bounded counts. Check that it always contains
an observation above the bound, either in these m layers
or in a final long part of the proposed left child.
All these are proof tests, without searches for non-equality.
