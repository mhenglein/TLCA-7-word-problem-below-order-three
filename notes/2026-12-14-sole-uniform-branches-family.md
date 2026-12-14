# A family with arbitrarily deep observations

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [test](2026-12-14-sole-uniform-branches-paths.md) · ordinary proof, part 3

Here is a finite construction proving
that the test of part 1 can work
with no direct leaf argument.
It also permits arbitrarily many
trailing arguments. The construction
aims for simplicity. A direct use
of the long paths below can give
very large trees.

Fix a≥0 and d≥2. We specify a
finite prefix-free set of addresses,
all ending in R, each with label
x or y. Every specified address
will begin with at least a left
steps and use at least d right
steps. In particular no specified
address can be a direct argument
of the initial y.

## 1. Placing the leaves

Start with the primary paths

    P_x = L^a R^d,    P_y = L^{a+1} R^d,

where powers here mean repeated
steps. At any stage take M larger
than every length specified so far
and larger than a. Write T=L^M R^d.
We may insert a new path vT for
any proper prefix v of an existing
path. If v is nonempty we can
insert T and vT together. Indeed
old paths are either incomparable
with v or continue beyond it to a
right step before M more steps.
No old path can be an initial part
of the new one. The new ones are
longer and if there are two they
differ at a right step, since v
is nonempty and shorter than M.
The initial a left steps and the
lower bound d on the number of
right steps are preserved.

* For each nonempty proper prefix
  v of P_z insert T and vT in
  this way. Choose T as Q with
  any label and label vT by z.
* For every proper prefix v of
  a primary path, including ε,
  insert two paths vT in separate
  stages with labels x and y.
  Each starts with vL. These are
  the two U required there.

Freeze this finite set. List all
its nonempty proper prefixes w.
For each such w append T and wT
in three separate stages, choosing
their ordered labels to give three
different pairs, for example xx,
xy and yx. These last witnesses
are used only to enforce overlap.
No further witnesses need be added.

## 2. Realizing the addresses in an application tree

At the designated leaves put their
labels. At every proper prefix make
an application node. For an absent
left branch insert the fixed tree

    C = y (x x) (x x) (x x).

At an absent right branch use x x
or any other application tree. The
right branches at L^j for 0≤j<a
are absent and may in particular
be the desired last a arguments,
in reverse order. Use nonleaves
there for the example with no
direct leaf.

At every proper prefix the left
operand has left depth at least
three. Indeed no specified leaf
ends in L, and along the left
edges one eventually reaches C.
This proves visibility of **all**
the required addresses, including
the suffix witnesses starting at
the root. The leftmost head is y.
If all free right branches on the
initial spine are nonleaves, every
argument after that y is an
application. The prefix-free set
supplies all three requirements
and all the overlap tests.

One can also choose the fillers to
avoid visible observations with
fewer than d right steps, counting
only paths ending at x,y. For the
absent left branches use C as above.
Its left operand at the root has
left depth two, so no path can
continue into C by the stated test.
The same holds with x x in every
absent right branch. The resulting
visible leaves are precisely those
specified. Thus a bound on the
number of right steps to a visible
leaf would lose passing instances.

This proves the family claim in
[the decision](2026-12-14-sole-uniform-branches.md).

## 3. Equal growth in all four evaluations

To force genuine growth, change
just the filler at the far left of
the whole tree to

    y ((y (y x)) y) ((x (x y)) x) (x x).

It still has left depth three, and
the very same addresses pass. Use
the fixed fillers of §2 everywhere
else. At every sufficiently large
j the [four evaluations](2026-12-14-sole-uniform-leaves-bounded.md)
all have maximum new layer index
**exactly j+1**.

Indeed on x high at j and y zero,
y (y x) has level j+2. Applying
this to y creates innermost index
j+1, for both stacks and prefixes.
On the opposite assignment use the
other displayed subtree. Each other
use of the high input inside these
two subtrees is either a single high
operator or an operand of index j.
Both completed subtrees are nonstacks
of level at most one. Thus the first
three spine products introduce no
larger index. In unchanged fillers
there is no mixed bottom, so every
new index stays at most j as in the
four-evaluation test. The remaining
applications in the specified tree
are literal J nodes, adding no layers.

Consequently this family also goes
beyond the direct bounded-index
argument. These are equal increases
of the four **layer indices**. They
do not assert the numerical hypotheses
of the earlier two-column theorem,
which uses different positions.
