# A single letter with no sufficient fixed inspection depth

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `61c4dc580ce5ea2bb8b6a59eae730e3dbcfe0a5a` · plan before proof

The [depth construction](2026-12-14-sole-uniform-depth.md)
varies the letter. Try instead to vary **only**
the stage i for a single simultaneous positive
tie, with j=i−1. In that case reversing x
and y exchanges exactly the two assignments.

1. Write a=x y. Take S to be the application
   of an E maximum of each kind, T its swap,
   V₂=S and V₃=(a T) (a a). Check the four
   maxima, route tests and unique possible
   comparison for each allowed choice in F.
   A preliminary symbolic probe of both
   comparisons through depth 12 found no
   disagreement. Treat this as inconclusive.
2. Compare whole terms at V₃(F) and the
   E source. The left sides should match
   literally or by S openings. On the right
   the strip of each large product has many
   common layers. Check preservation under
   all the surrounding products, including
   later-root tests, arbitrary parameters
   and choices entering the unselected side.
   Prove agreement below an unbounded depth.
3. Seek an actual separating observation
   by comparing the end of the first run
   with the beginning of the second. On
   the unary side use the return to the
   parameter. This should give a uniform
   decision despite failure of every fixed
   depth in the symbolic test. Distinguish
   it from any lower bound on decisions.
4. Independently replay the short and long
   observations, check a critical implication
   in Lean if useful, seek review and state
   the precise remaining question.

## Additional test suggested by the candidate

The two maxima occur together inside mirrored
subterms. This could answer the letter question
at the end of the [distance note](2026-12-14-sole-uniform-difference.md).
For both applications at all large i, compare
shortest distances from each source to each
target before any earlier later root. Use one
step per projected child, stripping as part
of the move. Also check the effect of a
separate cost for prefix removal. Try to
prove that all four distances are achieved
by entering the shared subterm on the left
and that the two differences are equal and
positive. Check rigorously for shorter paths
through inserted layers, earlier roots able
to regenerate a target, and visits to the
opposite source.
