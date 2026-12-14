# A direct jump in each row

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `54254c0e75f8067d97ede149f33d46b45d954bde` · plan before testing

At a positive tie in [the two-square proof](2026-12-14-sole-uniform-both.md)
write j=i+R−C and L=A₀=C+G−R. Assign E_j and F_i
together at stage i, with bounds f=i+R−1 and
p=j+L−1. Both openings preserve the next stage.
In both applications they can aim at the **same**
absent target F_{i+R}, meaning Z_{i+R−1} in the
unary cut. A comparison to a lower root suffices
if, on the two chosen paths, one can prevent an
intermediate match to a source assigned at this
stage. For a match to the original constant
reuse the initial lower root instead.

Test the following family, including the four
unit increases at the end of the previous proof.

* V_e=(x^C y) x for some e≥3,
  V_f=(y^{R+1} x) y for some f≥4.
* V_d is not x^u y for u≥0. This may be loosened.

In the ground comparison take only left steps,
then right and strip to each literal. A long
run after the E short part cannot overlap a long
F run unless the two start together. In the F
path this leaves a possible alignment with the
second run. Examine the preceding d−1 entries.

In the unary comparison first use the large
prefix observation on Z from [the comb argument](2026-12-14-sole-uniform-second-comb.md#5-observing-prefixes-instead-of-adding-distances).
In the U opening all right lengths on the main
spine are bounded independently of the index.
On the path through the right side of Z, long
right lengths are paired to correspondingly
long left lengths ending in high observations.
Thus neither source path should have an
intermediate Z match.

For a U match at a position with length >d
to the original parameter, project d−1 more
steps to get a Z match. Check the last positions
near the second product in this test. At length
exactly d on the right side of Z, the immediate
right operand has a high prefix count. At length
<d trace the remaining jump on the proposed U
as well. It must reach the very same later label,
on its own parameter. This forces equality of
the parameters. A shorter length would then
place a high Z on a periodic left trajectory.
Use the finite K paths to bound all possible
right observations on such a trajectory.

Validate direct exits, phase and prefix tests
on actual openings, and request independent
review. Further test whether the maximizers
can instead be nested. A single distance to
one target need not separate two sources.
Check separately the proposal to use differences
of shortest distances to both, and a possible
abstract obstruction when they agree.
