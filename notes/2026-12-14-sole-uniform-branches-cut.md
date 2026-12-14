# Applying the cutoff to paths with right steps

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-branches-paths.md) · ordinary proof, part 2

Use part 1 and the notation of [the
list exclusion](2026-12-14-sole-uniform-overlap-images.md).
In particular h is the height of A,
b≥h, M=b+h, K=M+2, N≥K+4, and r
in U is any rigid parameter. We
verify exactly what changes in
that proof and [the joint bound](2026-12-14-sole-uniform-overlap-cut.md).

## 1. List exclusion

On any representative of D_l(v)
we can recover the indicated list
entries up to equality as literal
subterms. Indeed each layer has
a B presentation, so part 1 §2
suffices inductively, including
at inactive roots. As before the
index K in U therefore supplies
a literal σ^K u with u≈r on every
representative of D₀(v).

At any v∈D compare S_v(a,c) with
a list image. In G and v nonempty
this is impossible by (1) in part 1.
The B of the image has arguments
0 and a rigid value. In U take
both children to get

    r ≈ S_{vL}(a,c),       D₀(w) ≈ S_{vR}(a,c)

where w is the operand of the image.
This time the right side of the
second comparison can be a whole
subtree from any branch of A.
It still evaluates a fixed expression
of height at most h. By part 1 §2
both inputs have representatives of
height strictly below the minimum
for r. Take them before evaluating
S_{vR}. The observation at K and
[the prefix origin lemma](2026-12-14-sole-uniform-overlap-images.md#1-where-a-large-prefix-could-come-from)
force a subterm agreeing with r
inside one of these smaller inputs.
This proves the exclusion in U,
including at ε. The [Lean origin
theorem](SoleUniformOverlap.lean)
permits any application tree here.

## 2. Recovery of symbolic operands

At an ordinary symbolic J under Φ
having a B presentation, take the
primary paths as in part 1 §2.
A first R on a proper prefix would
be a list image at a nonempty vertex
of D, excluded by §1. A first literal
B allows taking an actual operand
without going further. The terminal
position can itself be an image,
which is a symbolic subterm. Thus
each input has a representative
which is a symbolic proper subterm
under Φ. The same conclusion at
literal B uses injectivity.

With a proof of rank n from an
actual B to a symbolic J use the
precise paths in part 1 §3. The
first literal search is again along
a primary path, using equality at
H+1. In a fresh search at an
interruption use the actual old B
presentation of the symbolic J
there and apply the exclusion at H.
In particular we do not require an
R exclusion on every path Q at
the original root. This gives
opposing symbolic proper subterms
at the same reduced ranks as in
part 1 §3.

## 3. Comparison and the bound

Now apply [disjointness through
reflection](2026-12-14-sole-uniform-overlap-images.md#4-disjointness-and-nonreturn).
The arguments against T_M and
against a return to r need only
§§1–2, literal proper subterms
on B presentations, and literal
J children on classes without one.
All hold for both systems and
arbitrary ambient separate symbols.
In the list test each next pair
of inputs is obtained by §2. A G
list root still starts with zero,
and a U list image still has no
B presentation. At two list images
and an actual common reduct, use
the second operand of any surviving
B. At an opened layer the path
for the second input is P_y,
in place of a right choice at
one particular left depth. The
entire literal J path persists
to a proper subreduct since each
of its edges starts at a literal J.
This proves the same fixed reflection.

The [rank transfer](2026-12-14-sole-uniform-overlap-cut.md#1-rank-in-the-separate-system)
uses part 1 §3 on successive B
pairs for equal list shapes and
§2 on the old presentations in
a B rule. These restore both
symbolic operands without increasing
rank. In the [joint induction](2026-12-14-sole-uniform-overlap-cut.md#2-the-same-four-marks)
part 1 §2 gives small representatives
at all old B presentations. At a
mark against a symbolic image §2
gives a higher-ceiling proof at
strictly smaller positive starting
rank or rank zero on the high operand.
Thus the root h_{j−N} and the parameter
comparison are available exactly as
before. For literal symbolic B or
list layers against arbitrary small
representatives use part 1 §3.
Those choices give literal subterms
and preserve the small bound. At
a symbolic J with a B proof use §2
for the old presentation. At two
marks part 1 §3 supplies both
comparisons at reduced rank. The
transfer of a literal J for a
mark still uses the two actual
children with ordinary levels
through h on the symbolic side.
This accounts for all uses of
the earlier position test.

Hence the same H₀ bounds the
required ceiling. The [finite
translation](2026-12-14-sole-uniform-layer-finite.md)
uses the original alphabet and
indices. In particular the top
application of A is a forced J
since the primary paths are nonempty.
The preceding operator has left
depth at least three and remains
rigid in the compiled calculation.
With a nonstack second input the
first product supplies the required
left path, possibly by a named
C or S. No later step on this
path enters the nested observations.
Thus both directions of the
translation apply. See the [decision
and examples](2026-12-14-sole-uniform-branches.md).
