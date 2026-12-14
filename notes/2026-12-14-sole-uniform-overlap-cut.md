# Keeping the four questions with earlier observations

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-overlap-positions.md) · [part 2](2026-12-14-sole-uniform-overlap-images.md) · ordinary proof, part 3

Use part 1 for the positions, rank
and notation, part 2 for the two
specializations. We verify [the
moving ceiling](2026-12-14-sole-uniform-layer-ceiling.md)
and [the joint induction](2026-12-14-sole-uniform-layer-retain.md).
In particular the rank charge at a
B proof here is one.

## 1. Rank in the separate system

In any ambient system suppose Φs,Φt
have a proof of rank n between H
and H+1, with s,t in D_b. Induct
on rank to give s,t a proof of rank
at most n between the same ordinary
ceilings with separate ceiling H+1−N.

Use part 2 §5 at H and increase the
separate ceiling by one for equal
classes. This suffices for n=0.
For two pure terms keep the proof.
Every ordinary class has only ordinary
representatives since opening preserves
the occurrence of ambient special
symbols. For the rest use disjointness,
nonreturn and recognition at H+1.
Special values require equal offsets.
At positive ordinary prefixes take
the smaller proof on the stripped pair.

Two list images in G have the proof
on their two ends with rank at most
max(0,n−1), by N uses of the rank
lemma in part 1 on actual B pairs.
In U take the right child first.
Only a J proof or equal classes can
occur there by part 2 §2. Apply
induction and the R rule.

At ordinary nonpure rigid roots
use a J proof on the actual exposed
children if the proof is J. The
children specialize literally, and
are in D_b by the nonpure opening
bound. The necessary openings are
available at H+1−N on the special
symbols. This uses the fact that
an old class with a newly available
exposure has well-defined children
modulo the old equality. Apply
induction.

Finally at a B rule both symbolic
images have B presentations **at H**.
Use part 2 §3 for that ceiling.
The two operands of each presentation
are the images of symbolic proper
subterms up to ≡. For example

    Φs ≡ B(Φx,Φy)

with B(x,y) in D_b. Apply fixed
reflection to this identity and
increase the separate ceiling by
one as before. By injectivity the
pairwise comparisons on these
operands have exactly the required
premise proofs. Use induction and
rebuild B in the separate system.
There is no exception for a list
beneath a chain of J in this step,
by part 2 §2.

## 2. The same four marks

Take b=w=h+2, δ=w+2, i=N+δ≤H,
N≥b+h+8. Retain the success sets,
small representatives and statements
L,M,P of the joint induction. Thus
a small representative lies in T_i,
and a mark is B on 0 and an ordinary
level j in i−w<j≤i, with either
order and either stack or prefix.
A successful mark has a small literal
J representative at H, testing on
the inert z in the prefix case.

Here are the substitutions in that
induction. They avoid any universal
projection from J through a computed
slot. All uses of a B presentation
below specify its ceiling.

* For L at rank n use §1. In the
  resulting proof the symbolic sides
  have ordinary levels at most b.
  At a B rule their two old operand
  classes have small representatives
  by part 1 §2 at H. Use P on the
  smaller premise proofs. At a J
  rule the actual unmarked sides
  expose at H with small children,
  as before. Other cases and the
  specialization at N−1 are unchanged.
* For M against a mark, a U list
  image is impossible by part 2 §2.
  A G list image has B inputs zero
  and a rigid term, unlike a mark.
  At the remaining roots use the
  rank lemma of part 1 with the
  **mark** as the actual B. By part 2
  §3 a symbolic subterm supplies
  the high operand with a proof of
  rank at most max(0,n−1). Its root
  must be h_{j−N}, with the right
  specialization. Indeed every
  ordinary level on the symbolic
  side in M is at most b. Hence in
  U the parameter comparison uses
  P at smaller rank, or equal classes
  at n=0. Use L at the current rank
  to shift the mark on z or the stack,
  as in the joint induction §3.
* For M at a literal symbolic B
  against a small representative,
  part 1 §3 gives a small opponent
  to each actual argument, without
  opening the small term to computed
  slots. This also works through all
  N layers of a list image in G.
  In U the small representative
  opposite a list image must be J.
  Take its right child at smaller
  rank or rank zero, then use those
  N layers. Apply M to the proper
  symbolic subterms and rebuild the
  B or the list image at N−1.
* For M at a symbolic J against an
  unmarked small term, equal classes
  and a J rule use actual children
  as before. At a B proof use the
  two presentations at H. The first
  gives the images of proper symbolic
  subterms by part 2 §3. The second
  gives small representatives of its
  inputs by part 1 §2. Apply M on
  the two smaller proofs, then use
  fixed reflection and specialization
  on the old identity of the first
  side as in §1.
* For a literal small J opposite a
  mark by equal classes or a J rule,
  use M on both actual children of
  the mark opening. It is still the
  specialization of an opening with
  ordinary levels through h. This is
  the identical success transfer to
  i−1, using smaller proofs or rank
  zero. In particular it proves the
  decreasing inclusion for every H
  without any plateau assumption.
* For P at a B proof use part 1 §2
  at H to represent all four operands
  by small subterms. At a J proof
  comparing two marks, part 1 §3
  gives smaller proofs on the two
  pairs of literal operands. This
  forces the same type and index and
  gives P on their parameters. At
  one mark use the success transfer
  and the plateau assumption. The
  ordinary witness still accepts any
  small rigid parameter, including
  in a separate system. With literal
  small J on both sides use P on
  the two pairs of children.

This verifies all uses of argument
recovery in the induction, including
its rank-zero cases. At fixed H the
same 4w types and offsets suffice.
Writing m₀ for the maximum level
in the two evaluated inputs, take

    H₀ = max(m₀,b+h+9+δ)+4w+1.

As in [the bound](2026-12-14-sole-uniform-layer-retain.md#7-computing-the-bound)
a plateau exists for every H≥H₀.
Thus equality at H+1 gives equality
at H for the inputs. A finite proof
therefore suffices at H₀ whenever
they are equal. Both reductions to
a common reduct stay through H₀+h.

## 3. Finishing

Use [the finite translation](2026-12-14-sole-uniform-layer-finite.md)
with the same four families of names
through H₀+2h+1. The initial C is
rigid, possibly named, and there is
at least one more product, so the
final root at K and U is J. At
nonstack second arguments the initial
product and the subsequent spine
have the same path to the stripped
parameter as before. The product
induction and both directions of
translation use no restriction on
the computed slots. This proves
[the decision](2026-12-14-sole-uniform-overlap.md).
The proof is ordinary. In particular
we have not used the earlier abstract
Lean result assuming two projections
on every J.
