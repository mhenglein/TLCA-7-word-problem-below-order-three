# Siblings at a matched suffix

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `046b6b86bd8221f6a9395c88b5bee6576f35297a` · route before proof

Can one decide uniformly using
branches beside the necessary
suffix match, including the
example left in the [joint
test](2026-12-14-sole-uniform-pair.md)?

1. Use the second target D alone.
   At any actual position of a
   short comparison path, truncate
   the distance to the free D at
   the global old-start minimum δ.
   Below δ every path must use an
   inherited copy. Prove a compositional
   calculation of this distance
   without expanding recursive calls.
2. Calculate **the siblings** along
   each direct minimum word from
   P or Q. A competing match forces
   agreement along the suffix.
   Find effective bounds, including
   a representation for all sibling
   tests along long runs of left
   choices in positive layers.
3. Check the y,x,L,L′ example and
   the remaining unary ties in the
   last controls. Seek an infinite
   extension with arbitrary slots
   or multiplicities. Identify a
   limit if full separation fails.
4. Test the calculations independently
   where possible. Seek static review
   of proofs and examples. Record
   the relationship with the paired
   test and the remaining open
   question.

### A second obstruction at y,x

When m=f and the first slots
are y,x, the innermost visible
second-source layer carries the
first source on the left path.
A proposed match ending earlier
on that path would give a
nonempty left period through
the first source. Test whether
the low left behavior of ground
and unary rules rules this out.
Check the size of the additional
class and the case of a zero
period.
