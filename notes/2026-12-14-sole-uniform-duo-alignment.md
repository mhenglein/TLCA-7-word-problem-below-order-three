# Aligning two-slot runs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [cost](2026-12-14-sole-uniform-duo-cost.md) · ordinary proof, part 4

Use [the earlier alignment](2026-12-14-sole-uniform-final-y-ground.md)
with d=2 and α instead of ρ.
Each H_i starts with i−1
complete blocks, since a layer
even on a stack is rigid.
Require each ordinary symbolic
bound B to be above 2J₀.

## 1. The first event and fixed terms

Before the first raw, Y or
pure K on a symbolic left
walk use the same bounds B
as in the earlier proof. At
K(i,h_c) it still takes 2i−1
choices to the high action.
This uses the immediate left
parameter of Q. The F walk
bound, including symbolic Q,
is part 1 §3. Thus a probe for
k from part 3 §4 with

    k>B+(2α+3)(h+1),    N>k+q(k)+5

cannot succeed before that
event. If a raw or Y occurs
during the probe use part 3
§3 on its long list.

In the fixed-term proof use a
fixed level k₀=2J₀+1 in place
of 1. Look for an H_i start at
i≥k₀+2. Take derivatives a
further 2(k₀+2) choices first,
so the opposing long level
already exceeds k₀. Enlarge
C there above 2k₀+4h+20.
Before an encounter,
K(i,0) for i≤k₀+1 introduces
indices through k₀+h+2.
At K(i,j) for such i and
j>0 take 2i−1 choices to
H_j as before. The intermediate
bounds are through C+h+1.
If j≤k₀+1 the value of V
uses measured indices through
k₀+h+2, and H_j on this
nonstack still fits C. This
resets the bound. On unary
left paths return to the
original parameter as before.
Consequently a probe for k
above C+2h+(2α+3)(h+1)+D+10
forces an encounter by that
position. Here D bounds the
initial displacement. Its
block k₀ has the successful
readout of part 3 §1 with
no further spare layer needed
for that direction. This
contradicts part 3 §4 on
the other side. For example
keep more than q(k)+q(k₀)+10
spare layers through positions
2(k+2k₀+10)+D. All displacements
allowed in the earlier fixed
test are thus covered.

## 2. Alignment

The remaining alignment and
intermediate-range tests use
part 3 §4 with offset one in
a block. A first event occurs
within 2(k+1) plus displacement.
Exclude pure K by §1. For
alignment use a new level k′
above that distance and the
previous lower bounds, with
more than q(k′)+2 layers to
spare at both test positions.
The successful probes must
coincide. This aligns runs
and excludes Y against a
later Y or a run starting at
or after it, as before.

For the intermediate range
[of symbolic comparisons](2026-12-14-sole-uniform-spaced-ground-read.md#3-an-intermediate-range)
the case of K(i,j) with j>B
now uses part 2 §3. Its right
orbit has index j. No symbolic
image at B permits B<j<N.
At a free ordinary K in the
range its literal root suffices.
For large i use the same run
test as before. Thus one may
first choose the lower edge
of the finite range for the
event and fixed pure K tests
and then increase N to exclude
its finitely many derivatives
against raw or Y.

## 3. Intermediate marks

In [the ground lowering proof](2026-12-14-sole-uniform-spaced-ground-lower.md#1-intermediate-positions)
exclude a G at any proper
position as before by the
later run's successful probe.
Use k>B+(2α+3)(h+1), with
displacement bound 2(k+q(k)+6)
from the plain endpoint for
the last positions, and the
same argument for the shortened
list from layer one.

An E_j=K(1,j) has left child

    v_j=H_j(V(n₀,n_j)),

a long run. The same shift
argument one step later excludes
a match except possibly at the
very last position before
the plain endpoint. Include
one further step in the preceding
displacement bound.

At that position the operator
is a nonstack σ^p v and its
operand is V(n_{N−1},σ^p v).
Thus equality would imply
v ≡ v_j. Follow the right
choices of this last product.
They lead to its operand
through p layers, and along
the right spine of V as follows.

* If V ends in x, they reach
  either n_{N−1} or an orbit
  of index N−1. Indeed the
  immediate application on
  the final x has a rigid
  operator, positive stack
  or positive prefixed operator.
  The latter two give that
  orbit by part 1. Every
  intervening nonleaf is
  a nonstack. If an intermediate
  prefix must be stripped,
  agreement is already impossible.
  But E_j has the infinite rigid
  orbit of index j>N, contrary
  to part 2.
* If V ends in y, the right
  choices reach σ^p v. A
  positive count anywhere is
  again impossible. Thus for
  some t>0 we have

      v_j ≡ v ≡ Q_j(f_j^t(v_j)).

  Taking L would give a run
  H_j at a shift of one into
  v_j, since t>0. Section 2
  excludes this.

These arguments use full
ground openings for exclusions.
They prove the same intermediate
mark exclusion at the working
ceilings.
