# Equal positive distance differences in a genuine letter

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-mirror-route.md) · ordinary proof

The [fixed example](2026-12-14-sole-uniform-mirror.md)
also answers the question at the end of
[the displacement argument](2026-12-14-sole-uniform-difference.md).
A constant positive difference between the
distances to the two missing symbols is
possible for one and the same letter at
every large stage. This holds for both
applications of the comparison.

## 1. Statement

Take that letter and all its notation,
in particular j=i−1 and Z(t)=Z_{t−1}(r).
In the ground problem take X=F_{i+1} and
Y=E_i. In the unary problem use X=Z(i+1)
and Y=U_i on the formal rigid hole r.
The endpoint tests just the stated symbol.
Allow actual projections through the current
stage, stopping on any later symbol, a stack,
or the hole. Count one per child after
exposing J, plus τ for each prefix removed
at a nonstack. Take τ=0 or 1 throughout.
This includes both conventions for stripping.

| Source | X | Y |
|---|---|---|
| E_j | 6 | 9 |
| F_i | 3i+7 | 3i+10 |
| U_j | 3 | 3+τ |
| Z(i) | 3i+2 | 3i+2+τ |

These are **shortest** distances. In each
application subtract the first row from
the second. The differences are 3i+1
on the ground and 3i−1 on unary terms,
independently of the target. Use
m=5h+20 where h bounds the tail heights
and take i>4m+20, also above the
thresholds of the preceding arguments.

## 2. How much one layer costs

Use the exact [delayed formulas](2026-12-14-sole-uniform-window.md#1-products-with-a-delayed-layer).
In A*(a₀,b₀), take b₀ a nonstack. Three
left choices arrive at stripped b₀.
There is no prefix charge on these choices.
No rigid input of this layer can be reached
by fewer than three child choices, treating
the inputs as opaque except for sorts and
prefixes. Indeed the positions at depth two
are, with e=a₀·b₀,

    LL   b₀ · a₀,         LR   S(a₀,b₀),
    RL   e · T(a₀,b₀),    RR   e · e.

The first is rigid with stripped b₀ on the
left on exposure. The second has nonstack
operator since x² y is nonstack, and the
last two have nonstack operator e. All
four have explicit rigid roots independent
of the stripped inputs. Use A* conventions
also inside S,T. The same observation applies
to a U name exposing such a layer.

In particular a path entering the original
rigid end of k such layers has length at
least 3k. This also bounds paths to symbols
which can only originate in that end.
Substitution into opaque rigid holes commutes
with exposures and strips until entering a
hole, including when its contents would
occur in several copies. Thus the bound
allows entry on any branch. We next check
separately for targets regenerated outside
the holes.

## 3. A bound against shortcuts on the ground

To each K(p,q) give the rank

    ρ(p,q) = max(p−q, q−p+2).

In particular diagonals have rank two and
both targets have rank i+1. On a path
consider consecutive positions with K
roots, including the start if applicable.
Between them the only new K literals from
unary openings are small or diagonal by
[the product bounds](2026-12-14-sole-uniform-both.md#2-the-positive-restriction).
Hence at a next visit of rank >m the
literal comes from the preceding K opening.
Without a preceding K it must already occur
in the initial expression. This origin
statement concerns actual syntax expanded
at any delays.

**Step bound.** For a preceding rank t the
next rank is ≤max(m,t+1). An increase above
both m and t costs at least four child
choices between the visits.

* At p>1,q>0 the only off-diagonal
  possibilities above m are K(q,p−1)
  and K(p−1,q). Substitution in ρ gives
  the bound. At either column below
  row index 2h+5 the maximum new coordinate
  is at most max(p−1,q)+h+1 and the
  rank is ≤m.
* At E_q with q large, the only literals
  above m that may occur are F_q, F_{q+2}
  and E_{q+1}. At F_p with p large they
  are F_{p−1}, F_{p+1} and E_p. These lists
  follow from the records in §1 of the
  fixed example, ignoring diagonals. They
  give the stated bound since the ranks
  of E_q,F_p are q+1,p respectively.
* At p>1 a literal above m in the opening
  must be in the rigid inner A* body.
  At least one outer layer is present.
  It takes three choices even to enter
  the next rigid expression, and its root
  is not K. This gives four. At E_q an
  increase above m can occur only inside
  M=S(E). The product D=J(F_q,A*(F_q,M))
  is the left child, so reaching M already
  takes at least five choices. The other
  branch V(E) has only F_q and small or
  diagonal literals.

Consequently starting with all K ranks ≤m
requires at least 4(i+1−m)>3i+10 steps to
either target. Count increases of the rank
above the floor m between successive visits.
This argument applies also with rigid holes
left inert. It allows arbitrary reopening
of low K and unary symbols. Stopping some
rules earlier can only remove paths.

## 4. The ground distances

Expose E_j, or start inside F at V(F).
In both cases the left child is

    D = J(F_j,A*(F_j,M)),      M = J(X,A*(X,σY)).

On their other branches the only K
literals above m are copies of F_j.
To see this use the formulas for the two
right children in §3 of the fixed example.
Inside b=T(E) there is only F_j besides
diagonal and low literals. The same calculation
works at w=S(F) on the ground by interchange.
The layers leading to H_i add only small
or diagonal K.

In a budget of thirteen choices from E_j
or V(F), any route to either target must
enter M. Indeed leave M and F_j opaque.
The remaining ranks are ≤m. Entry into
F_j alone cannot help either, since in
its opening there are j−1 outer layers
around a rigid body. Avoiding entry to that
body leaves only small or diagonal K and
entering it costs at least 3(j−1)>13.
By §2 entering M from the start takes
at least five choices, attained by LRLLL.
From M take L for X or RLLL for Y.
These are minimal by §2 with b₀=σY.
There is no charge on any of these steps.
In particular the path to Y does not pass
through X. This proves the first row and
the same distances from V(F).

From F_i itself the i−1 outer layers cost
at least 3(i−1) to reach the inner body,
attained by left choices. Again, treating
the body as opaque leaves only ranks ≤m.
The body is

    J(H_i(w), A*(H_i(w),V(F))).

Here w=S(F) is rigid, as above. There are
at most thirteen choices left to meet the
claimed upper bounds. Entry into H_i(w)
cannot suffice since its i layers again
require at least 3i choices to reach w.
Outside H_i(w) and V(F) only ranks ≤m
are available. Hence reaching V(F) is
necessary. This takes at least four more
choices, attained by RLLL. This proves the
second row, including both upper bounds
by concatenation. All exhibited paths
avoid any later root before their endpoint.

## 5. The unary distances

Expose U_j or use V(F) in this application.
The common left child is

    D = J(Z(j),M),      M = J(X,σY).

The other branches are as in §3 of the
fixed example. Outside M and Z(j) no
target can occur there, even after further
projections. Indeed at b=T(E), y² x
uses Z(j), y y uses S_j(r), and y x
uses Z(j). All other operations in b are
on two nonstacks. Likewise w=S(F) uses
the ordinary product at x x, again on
nonstacks. All further products and
delay layers here are on nonstacks.
Their new names can only be designated
squares, which also open using just
nonstacks. One can equivalently keep
Z(j) and M inert throughout this check.
The parameter r is already inert.

Entering Z(j) still requires going through
a right child and j−1 layers to reach its
innermost body. Outside that body the
same nonstack argument applies. Therefore
within four choices one must enter M.
The paths LRL and LRR are shortest,
the latter requiring one additional strip
when counted. This gives the third row.

From Z(i) take R, then 3(i−1) left choices
to the inner body

    J(J(r,D(r,0,i,w)), V(F)),

where the four-argument D denotes a delay.
The initial R and at least that many layer
choices are compulsory by the same reasoning.
Its left child cannot help in the remaining
budget of five, by the i layers on w and
the nonstack calculation. Taking R to V(F)
therefore gives the last row by the distances
already proved. These paths too avoid all
earlier later roots.

Thus the constant difference case cannot
be dismissed even for these numerical
rules. The longer observation of the
fixed example resolves this particular
tie. It remains open whether a uniformly
bounded number of **whole runs** suffices
for the other ties.
